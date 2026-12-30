#!/usr/bin/env node
// Wasm32 benchmark runner and bloodline.bench/1 combiner (RFC-0015).
// Measures the four simulation workloads under freestanding `bloodline.wasm`,
// measures `wasm_gzip_bytes` (`gzip -9`), and optionally merges a native
// `bloodline.bench/1` JSON document into one combined result document.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import zlib from 'node:zlib';

const FNV_OFFSET_BASIS = 14695981039346656037n;
const FNV_PRIME = 1099511628211n;
const U64_MASK = 0xffffffffffffffffn;
const LOG_HEADER_SIZE = 96;
const LOG_RECORD_SIZE = 32;
const WASM_INITIAL_OUT_BYTES = 8 * 1024 * 1024;

export const WASM_WORKLOADS = Object.freeze([
  { id: 'raft3-calm', protocol: 1, nodes: 3, profile: 0 },
  { id: 'raft3-default', protocol: 1, nodes: 3, profile: 1 },
  { id: 'raft5-storm', protocol: 1, nodes: 5, profile: 2 },
  { id: 'vein1-storm', protocol: 2, nodes: 1, profile: 2 },
]);

export function fnv1a64Bytes(buf) {
  let h = FNV_OFFSET_BASIS;
  for (let i = 0; i < buf.length; i++) {
    h = ((h ^ BigInt(buf[i])) * FNV_PRIME) & U64_MASK;
  }
  return h;
}

export function combineTraceHashes(hashes) {
  let h = FNV_OFFSET_BASIS;
  for (const v of hashes) {
    const x = BigInt(v) & U64_MASK;
    for (let b = 0n; b < 8n; b++) {
      const byte = (x >> (b * 8n)) & 0xffn;
      h = ((h ^ byte) * FNV_PRIME) & U64_MASK;
    }
  }
  return h;
}

export function hex64(v) {
  return (BigInt(v) & U64_MASK).toString(16).padStart(16, '0');
}

export function computeQuartiles(raw) {
  if (!Array.isArray(raw) || raw.length === 0) {
    return { q1: 0, median: 0, q3: 0 };
  }
  const sorted = [...raw].sort((a, b) => a - b);
  const q = (p) => {
    if (sorted.length === 1) return sorted[0];
    const pos = p * (sorted.length - 1);
    const lo = Math.floor(pos);
    const hi = Math.min(sorted.length - 1, lo + 1);
    const frac = pos - lo;
    return sorted[lo] + frac * (sorted[hi] - sorted[lo]);
  };
  return { q1: q(0.25), median: q(0.5), q3: q(0.75) };
}

function round2(v) {
  return Math.round(v * 100) / 100;
}

/**
 * Collect sanitized runner metadata with zero hostname or username (RED-4).
 */
export function collectRunnerInfo() {
  const cpus = os.cpus() || [];
  const rawOs = os.platform();
  const normOs = rawOs === 'darwin' ? 'macos' : rawOs;
  const rawArch = os.arch();
  const normArch = rawArch === 'x64' ? 'x86_64' : rawArch;
  return {
    os: normOs,
    arch: normArch,
    cpu: cpus[0]?.model ? String(cpus[0].model).trim() : 'unknown',
    cores: cpus.length || 1,
    ci: Boolean(process.env.CI),
  };
}

function currentCommitSha() {
  if (process.env.GITHUB_SHA && /^[0-9a-f]{40}$/.test(process.env.GITHUB_SHA)) {
    return process.env.GITHUB_SHA;
  }
  try {
    return execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
  } catch {
    return '0'.repeat(40);
  }
}

export function validateBenchDoc(doc) {
  const errors = [];
  if (!doc || typeof doc !== 'object') return ['document must be an object'];
  if (doc.schema !== 'bloodline.bench/1') errors.push(`unexpected schema: ${doc.schema}`);
  if (typeof doc.engine_version !== 'string' || !doc.engine_version) errors.push('missing engine_version');
  if (typeof doc.commit !== 'string' || !/^[0-9a-f]{40}$/.test(doc.commit)) errors.push(`invalid commit: ${doc.commit}`);
  if (typeof doc.toolchain !== 'string' || !doc.toolchain) errors.push('missing toolchain');
  if (typeof doc.timestamp !== 'string' || !doc.timestamp) errors.push('missing timestamp');
  if (!doc.runner || typeof doc.runner !== 'object') {
    errors.push('missing runner object');
  } else {
    for (const forbidden of ['host', 'hostname', 'user', 'username']) {
      if (forbidden in doc.runner) errors.push(`RED-4 violation: runner contains '${forbidden}'`);
    }
    for (const req of ['os', 'arch', 'cpu', 'cores', 'ci']) {
      if (!(req in doc.runner)) errors.push(`runner missing '${req}'`);
    }
  }
  if (!Array.isArray(doc.results) || doc.results.length === 0) {
    errors.push('results must be a non-empty array');
  } else {
    for (let i = 0; i < doc.results.length; i++) {
      const r = doc.results[i];
      for (const req of ['workload', 'target', 'metric', 'unit', 'samples', 'median', 'q1', 'q3', 'trace_hash']) {
        if (!(req in r)) errors.push(`results[${i}] missing '${req}'`);
      }
      if (typeof r.trace_hash !== 'string' || !/^[0-9a-f]{16}$/.test(r.trace_hash)) {
        errors.push(`results[${i}] invalid trace_hash: ${r.trace_hash}`);
      }
    }
  }
  return errors;
}

function createWasmRunner(wasmBytes) {
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod, {});
  const exp = inst.exports;
  exp.__wasm_call_ctors?.();
  if (!exp.memory || !exp.blood_alloc || !exp.blood_free || !exp.bl_profile || !exp.bl_run) {
    throw new Error('wasm module missing required blood_alloc/blood_free/bl_* exports');
  }
  return {
    memory: exp.memory,
    bl_alloc: (n) => exp.blood_alloc(n, 16) >>> 0,
    bl_free: (ptr, n) => exp.blood_free(ptr, n),
    bl_profile: exp.bl_profile,
    bl_run: exp.bl_run,
  };
}

function buildWasmConfig(runner, protocol, nodes, profile, maxEvents) {
  const outPtr = Number(runner.bl_alloc(80));
  try {
    const packed = BigInt(runner.bl_profile(protocol, profile, outPtr, 80));
    const status = Number(packed >> 32n);
    if (status !== 0) {
      throw new Error(`bl_profile(${protocol}, ${profile}) failed with status ${status}`);
    }
    const cfg = Buffer.from(new Uint8Array(runner.memory.buffer, outPtr, 80));
    cfg.writeUInt8(nodes, 3);
    cfg.writeUInt32LE(maxEvents, 4);
    return cfg;
  } finally {
    runner.bl_free(outPtr, 80);
  }
}

function runWasmOnce(runner, cfgBytes, seed, outCap) {
  const cfgPtr = Number(runner.bl_alloc(80));
  let cap = outCap;
  let outPtr = Number(runner.bl_alloc(cap));
  try {
    new Uint8Array(runner.memory.buffer, cfgPtr, 80).set(cfgBytes);
    let packed = BigInt(runner.bl_run(BigInt(seed), cfgPtr, 80, outPtr, cap));
    let status = Number(packed >> 32n);
    let len = Number(packed & 0xffffffffn);
    if (status === 2) {
      runner.bl_free(outPtr, cap);
      cap = len;
      outPtr = Number(runner.bl_alloc(cap));
      packed = BigInt(runner.bl_run(BigInt(seed), cfgPtr, 80, outPtr, cap));
      status = Number(packed >> 32n);
      len = Number(packed & 0xffffffffn);
    }
    if (status !== 0) {
      throw new Error(`bl_run failed on seed ${seed} with status ${status}`);
    }
    const logBuf = Buffer.from(new Uint8Array(runner.memory.buffer, outPtr, len));
    const recCount = (logBuf.length - LOG_HEADER_SIZE) / LOG_RECORD_SIZE;
    let lastTimeUs = 0n;
    for (let i = 0; i < recCount; i++) {
      const off = LOG_HEADER_SIZE + i * LOG_RECORD_SIZE;
      const kind = logBuf.readUInt8(off + 8);
      if (kind === 14) {
        const vKind = logBuf.readUInt8(off + 11);
        throw new Error(`wasm workload violated on seed ${seed} (kind=${vKind})`);
      }
      lastTimeUs = logBuf.readBigUInt64LE(off);
    }
    return {
      records: recCount,
      virtualUs: Number(lastTimeUs),
      traceHash: fnv1a64Bytes(logBuf),
      memBytes: runner.memory.buffer.byteLength,
      nextCap: cap,
    };
  } finally {
    runner.bl_free(cfgPtr, 80);
    runner.bl_free(outPtr, cap);
  }
}

export function runWasmBenchmarks({
  wasmPath,
  samples = 15,
  warmup = 3,
  maxEvents = 200_000,
  seeds = 10,
  mergeNativePath = '',
}) {
  const wasmBytes = fs.readFileSync(wasmPath);
  const gzipBytes = zlib.gzipSync(wasmBytes, { level: 9 }).length;
  const wasmHash = fnv1a64Bytes(wasmBytes);
  const runner = createWasmRunner(wasmBytes);

  const results = [];

  if (mergeNativePath) {
    const nativeDoc = JSON.parse(fs.readFileSync(mergeNativePath, 'utf8'));
    if (Array.isArray(nativeDoc.results)) {
      results.push(...nativeDoc.results);
    }
  }

  let outCap = WASM_INITIAL_OUT_BYTES;
  for (const w of WASM_WORKLOADS) {
    const cfgBytes = buildWasmConfig(runner, w.protocol, w.nodes, w.profile, maxEvents);
    const epsSamples = [];
    const hrsSamples = [];
    const memSamples = [];
    let expectedHash = null;

    for (let pass = 0; pass < warmup + samples; pass++) {
      const hashes = [];
      let totalEvents = 0;
      let totalVirtualUs = 0;
      let peakMem = 0;
      const t0 = performance.now();
      for (let seed = 1; seed <= seeds; seed++) {
        const r = runWasmOnce(runner, cfgBytes, seed, outCap);
        outCap = r.nextCap;
        totalEvents += maxEvents;
        totalVirtualUs += r.virtualUs;
        if (r.memBytes > peakMem) peakMem = r.memBytes;
        hashes.push(r.traceHash);
      }
      const wallS = Math.max((performance.now() - t0) / 1000, 1e-9);
      const combined = combineTraceHashes(hashes);
      if (expectedHash === null) {
        expectedHash = combined;
      } else if (expectedHash !== combined) {
        throw new Error(`wasm workload '${w.id}' trace_hash mismatch across samples`);
      }

      if (pass >= warmup) {
        epsSamples.push(totalEvents / wallS);
        hrsSamples.push(totalVirtualUs / 3_600_000_000 / wallS);
        memSamples.push(peakMem / w.nodes);
      }
    }

    const hashHex = hex64(expectedHash ?? 0n);
    const epsQ = computeQuartiles(epsSamples);
    const hrsQ = computeQuartiles(hrsSamples);
    const memQ = computeQuartiles(memSamples);
    results.push(
      {
        workload: w.id,
        target: 'wasm',
        metric: 'events_per_sec',
        unit: '1/s',
        samples,
        median: round2(epsQ.median),
        q1: round2(epsQ.q1),
        q3: round2(epsQ.q3),
        trace_hash: hashHex,
      },
      {
        workload: w.id,
        target: 'wasm',
        metric: 'sim_hours_per_sec',
        unit: 'h/s',
        samples,
        median: round2(hrsQ.median),
        q1: round2(hrsQ.q1),
        q3: round2(hrsQ.q3),
        trace_hash: hashHex,
      },
      {
        workload: w.id,
        target: 'wasm',
        metric: 'peak_heap_bytes_per_node',
        unit: 'B',
        samples,
        median: round2(memQ.median),
        q1: round2(memQ.q1),
        q3: round2(memQ.q3),
        trace_hash: hashHex,
      }
    );
  }

  results.push({
    workload: 'module',
    target: 'wasm',
    metric: 'wasm_gzip_bytes',
    unit: 'B',
    samples: 1,
    median: gzipBytes,
    q1: gzipBytes,
    q3: gzipBytes,
    trace_hash: hex64(wasmHash),
  });

  return {
    schema: 'bloodline.bench/1',
    engine_version: '0.1.0',
    commit: currentCommitSha(),
    toolchain: '0.0.28',
    timestamp: new Date().toISOString().replace(/\.\d{3}Z$/, 'Z'),
    runner: collectRunnerInfo(),
    results,
  };
}

function parseArgs(argv) {
  const opts = {
    wasmPath: '/tmp/bloodline.wasm',
    samples: 15,
    warmup: 3,
    maxEvents: 200_000,
    seeds: 10,
    mergeNativePath: '',
    outPath: '',
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`missing value for ${a}`);
      return argv[++i];
    };
    if (a === '--wasm') opts.wasmPath = next();
    else if (a === '--samples') opts.samples = Number(next());
    else if (a === '--warmup') opts.warmup = Number(next());
    else if (a === '--max-events') opts.maxEvents = Number(next());
    else if (a === '--seeds') opts.seeds = Number(next());
    else if (a === '--merge-native') opts.mergeNativePath = next();
    else if (a === '--out') opts.outPath = next();
    else throw new Error(`unknown argument: ${a}`);
  }
  return opts;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  const doc = runWasmBenchmarks(opts);
  const errs = validateBenchDoc(doc);
  if (errs.length > 0) {
    console.error(`invalid bloodline.bench/1 document: ${errs.join('; ')}`);
    process.exit(1);
  }
  const text = JSON.stringify(doc, null, 2) + '\n';
  if (opts.outPath) {
    fs.mkdirSync(path.dirname(path.resolve(opts.outPath)), { recursive: true });
    fs.writeFileSync(opts.outPath, text, 'utf8');
  } else {
    process.stdout.write(text);
  }
}
