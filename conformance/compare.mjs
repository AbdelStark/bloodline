#!/usr/bin/env node
// Cross-engine byte-for-byte conformance comparer (RFC-0012#comparison).
// Compares binary event logs produced by Lean (`bloodline-spec`) and native Blood
// (`bloodline replay`) across the shared seed set, reporting the exact 0-based event
// index, differing field, 5 preceding decoded records, and both engines' records on
// any divergence. A crashed engine is always a hard failure, never a skip.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import {
  BUG_CODES,
  PROTOCOL_CODES,
  encodeSharedConfig,
  formatGoldenTsv,
  generateGolden,
  parseGoldenTsv,
  parseSeedsTsv,
  runKey,
  validateGoldenResults,
  validateSeedMix,
} from './check-golden.mjs';
import { resolveBloodBin } from './compile_fail.mjs';

const execFileAsync = promisify(execFile);

const LOG_HEADER_SIZE = 96;
const LOG_RECORD_SIZE = 32;
const FNV_OFFSET_BASIS = 14695981039346656037n;
const FNV_PRIME = 1099511628211n;
const U64_MASK = 0xffffffffffffffffn;

const RECORD_KIND_NAMES = Object.freeze({
  1: 'Epoch',
  2: 'Boot',
  3: 'Crash',
  4: 'Send',
  5: 'Blocked',
  6: 'Deliver',
  7: 'Discard',
  8: 'Timer',
  9: 'Request',
  10: 'Write',
  11: 'Fsync',
  12: 'Fault',
  13: 'Observe',
  14: 'Violation',
  15: 'DiskImage',
  16: 'End',
});

const SUPPORTED_ENGINES = new Set(['lean', 'native', 'wasm']);
const SUPPORTED_PROTOCOLS = new Set(['echo', 'raft', 'vein']);
const WASM_INITIAL_OUT_BYTES = 4 * 1024 * 1024;
const DEFAULT_RANDOM_MAX_EVENTS = 500;

function splitmix64Next(state) {
  let z = (state + 0x9e3779b97f4a7c15n) & U64_MASK;
  const nextState = z;
  z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
  z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
  return { value: (z ^ (z >> 31n)) & U64_MASK, state: nextState };
}

/**
 * Validate an 80-byte RFC-0006 config Buffer against all RFC-0003 / RFC-0006 bounds.
 * Throws an Error naming the offending field if invalid.
 */
export function validateConfigBytes(buf) {
  if (!Buffer.isBuffer(buf) || buf.length !== 80) {
    throw new Error(`config length must be 80 bytes, got ${buf ? buf.length : 0}`);
  }
  const version = buf.readUInt8(0);
  const protocol = buf.readUInt8(1);
  const bug = buf.readUInt8(2);
  const nodes = buf.readUInt8(3);
  if (version !== 1) throw new Error(`version=${version} (expected 1)`);
  if (protocol < 1 || protocol > 3) throw new Error(`protocol=${protocol} (expected 1..3)`);
  const maxBug = protocol === 1 ? 2 : protocol === 2 ? 1 : 0;
  if (bug > maxBug) throw new Error(`bug=${bug} out of range for protocol ${protocol}`);
  if (protocol === 1) {
    if (nodes !== 3 && nodes !== 5) throw new Error(`nodes=${nodes} (expected 3 or 5 for raft)`);
  } else if (nodes < 1 || nodes > 8) {
    throw new Error(`nodes=${nodes} (expected 1..8)`);
  }

  const check = (name, off, lo, hi) => {
    const v = buf.readUInt32LE(off);
    if (v < lo || v > hi) throw new Error(`${name}=${v} out of range (${lo}..${hi})`);
    return v;
  };
  check('max_events', 4, 1, 10_000_000);
  check('epoch_us', 8, 1_000, 60_000_000);
  const latMin = check('latency_min_us', 12, 1, 10_000_000);
  const latMax = check('latency_max_us', 16, 1, 10_000_000);
  if (latMin > latMax) throw new Error(`latency_min_us=${latMin} > latency_max_us=${latMax}`);
  check('drop_ppm', 20, 0, 1_000_000);
  check('dup_ppm', 24, 0, 1_000_000);
  check('reorder_ppm', 28, 0, 1_000_000);
  check('reorder_window_us', 32, 1, 60_000_000);
  check('partition_ppm', 36, 0, 1_000_000);
  check('partition_asym_ppm', 40, 0, 1_000_000);
  check('crash_ppm', 44, 0, 1_000_000);
  check('downtime_max_us', 48, 1, 60_000_000);
  check('clock_drift_ppm', 52, 0, 100_000);
  check('clock_jump_ppm', 56, 0, 1_000_000);
  check('clock_jump_max_us', 60, 1, 60_000_000);
  check('disk_lose_ppm', 64, 0, 1_000_000);
  check('disk_tear_ppm', 68, 0, 1_000_000);
  const rollback = check('rollback_ppm', 72, 0, 1_000_000);
  if (protocol === 1 && rollback !== 0) throw new Error(`rollback_ppm=${rollback} must be 0 for raft`);
  const clientInt = buf.readUInt32LE(76);
  if (clientInt !== 0 && (clientInt < 100 || clientInt > 60_000_000)) {
    throw new Error(`client_interval_us=${clientInt} out of range (0 or 100..60000000)`);
  }
}

/**
 * Deterministic RFC-0012 random differential test generator.
 * Draws each field uniformly within RFC-0003 bounds, forcing half of all `*_ppm`
 * probabilities to 0 or their maximum (1,000,000, or 100,000 for clock_drift_ppm).
 */
export function generateRandomRuns(
  count,
  genSeed,
  { protocol = 'echo', maxEvents = DEFAULT_RANDOM_MAX_EVENTS } = {},
) {
  let state = BigInt(genSeed) & U64_MASK;
  const next = () => {
    const res = splitmix64Next(state);
    state = res.state;
    return res.value;
  };
  const drawRange = (lo, hi) => {
    const span = BigInt(hi - lo + 1);
    return lo + Number(next() % span);
  };
  const drawPpm = (maxPpm = 1_000_000) => {
    const mode = next() & 3n;
    if (mode === 0n) return 0;
    if (mode === 1n) return maxPpm;
    return drawRange(0, maxPpm);
  };

  const protoCode = PROTOCOL_CODES[protocol];
  if (protoCode === undefined) {
    throw new Error(`unsupported protocol '${protocol}'`);
  }
  const bugNames = Object.keys(BUG_CODES[protocol]);
  const runs = [];

  for (let i = 0; i < count; i++) {
    const bug = bugNames[drawRange(0, bugNames.length - 1)];
    const bugCode = BUG_CODES[protocol][bug];
    const nodes = protocol === 'raft' ? (drawRange(0, 1) === 0 ? 3 : 5) : drawRange(1, 8);
    const latA = drawRange(1, 10_000_000);
    const latB = drawRange(1, 10_000_000);
    const latMin = Math.min(latA, latB);
    const latMax = Math.max(latA, latB);
    const clientInterval = drawRange(0, 9) === 0 ? 0 : drawRange(100, 60_000_000);

    const buf = Buffer.alloc(80);
    buf.writeUInt8(1, 0);
    buf.writeUInt8(protoCode, 1);
    buf.writeUInt8(bugCode, 2);
    buf.writeUInt8(nodes, 3);
    buf.writeUInt32LE(drawRange(1, maxEvents), 4);
    buf.writeUInt32LE(drawRange(1_000, 60_000_000), 8);
    buf.writeUInt32LE(latMin, 12);
    buf.writeUInt32LE(latMax, 16);
    buf.writeUInt32LE(drawPpm(1_000_000), 20);
    buf.writeUInt32LE(drawPpm(1_000_000), 24);
    buf.writeUInt32LE(drawPpm(1_000_000), 28);
    buf.writeUInt32LE(drawRange(1, 60_000_000), 32);
    buf.writeUInt32LE(drawPpm(1_000_000), 36);
    buf.writeUInt32LE(drawPpm(1_000_000), 40);
    buf.writeUInt32LE(drawPpm(1_000_000), 44);
    buf.writeUInt32LE(drawRange(1, 60_000_000), 48);
    buf.writeUInt32LE(drawPpm(100_000), 52);
    buf.writeUInt32LE(drawPpm(1_000_000), 56);
    buf.writeUInt32LE(drawRange(1, 60_000_000), 60);
    buf.writeUInt32LE(drawPpm(1_000_000), 64);
    buf.writeUInt32LE(drawPpm(1_000_000), 68);
    buf.writeUInt32LE(protocol === 'raft' ? 0 : drawPpm(1_000_000), 72);
    buf.writeUInt32LE(clientInterval, 76);

    validateConfigBytes(buf);
    const seed = next().toString();
    runs.push({
      profile: 'random',
      protocol,
      nodes,
      bug,
      seed,
      configB64: buf.toString('base64url'),
    });
  }

  return runs;
}

function buildWasmEnv() {
  const env = { ...process.env };
  const extraPaths = [];
  for (const dir of [
    '/opt/homebrew/opt/llvm/bin',
    '/opt/homebrew/opt/lld/bin',
    '/usr/lib/llvm-18/bin',
  ]) {
    if (fs.existsSync(dir)) {
      extraPaths.push(dir);
    }
  }
  if (extraPaths.length > 0) {
    env.PATH = `${extraPaths.join(path.delimiter)}${path.delimiter}${env.PATH ?? ''}`;
  }
  return env;
}

/**
 * Create a reusable WebAssembly runner for `bl_run`.
 * Reuses one compiled `WebAssembly.Module` and active instance across runs,
 * and discards the instance after any trap so the next run gets a fresh instance.
 */
export async function createWasmRunner(wasmBytes) {
  const mod = await WebAssembly.compile(wasmBytes);
  let instance = null;

  function ensureInstance() {
    if (!instance) {
      instance = new WebAssembly.Instance(mod, {});
      instance.exports.__wasm_call_ctors?.();
    }
    return instance.exports;
  }

  return {
    run(row) {
      const cfgB64 = row.configB64 ?? encodeSharedConfig(row);
      const cfgBytes = Buffer.from(cfgB64, 'base64url');
      if (cfgBytes.length !== 80) {
        throw new Error(`wasm runner expected 80-byte config, got ${cfgBytes.length}`);
      }
      const seed = BigInt(row.seed);
      const exports = ensureInstance();

      let cfgPtr = 0;
      let outPtr = 0;
      let outCap = WASM_INITIAL_OUT_BYTES;

      try {
        cfgPtr = exports.blood_alloc(80, 16) >>> 0;
        if (cfgPtr === 0) throw new Error('wasm blood_alloc(80, 16) returned null');
        new Uint8Array(exports.memory.buffer, cfgPtr, 80).set(cfgBytes);

        outPtr = exports.blood_alloc(outCap, 16) >>> 0;
        if (outPtr === 0) throw new Error(`wasm blood_alloc(${outCap}, 16) returned null`);

        let packed = BigInt.asUintN(64, exports.bl_run(seed, cfgPtr, 80, outPtr, outCap));
        let status = Number(packed >> 32n);
        let length = Number(packed & 0xffffffffn);

        if (status === 2) {
          exports.blood_free(outPtr, outCap);
          outPtr = 0;
          outCap = length;
          outPtr = exports.blood_alloc(outCap, 16) >>> 0;
          if (outPtr === 0) throw new Error(`wasm blood_alloc(${outCap}, 16) returned null`);
          packed = BigInt.asUintN(64, exports.bl_run(seed, cfgPtr, 80, outPtr, outCap));
          status = Number(packed >> 32n);
          length = Number(packed & 0xffffffffn);
        }

        if (status !== 0) {
          throw new Error(`wasm bl_run failed (status=${status}, len=${length})`);
        }

        return Buffer.from(new Uint8Array(exports.memory.buffer, outPtr, length));
      } catch (err) {
        if (err instanceof WebAssembly.RuntimeError) {
          // Discard trapped instance per RFC-0014 so subsequent runs instantiate cleanly.
          instance = null;
          throw new Error(`wasm trap: ${err.message}`);
        }
        throw err;
      } finally {
        if (instance) {
          if (outPtr !== 0) exports.blood_free(outPtr, outCap);
          if (cfgPtr !== 0) exports.blood_free(cfgPtr, 80);
        }
      }
    },
  };
}

/**
 * Compute RFC-0006 64-bit FNV-1a trace hash as 16 lowercase hex digits.
 */
export function fnv1a64Hex(buf) {
  let h = FNV_OFFSET_BASIS;
  for (let i = 0; i < buf.length; i++) {
    h ^= BigInt(buf[i]);
    h = (h * FNV_PRIME) & U64_MASK;
  }
  return h.toString(16).padStart(16, '0');
}

/**
 * Map a byte offset inside the 96-byte RFC-0006 log header to its field name.
 */
export function headerFieldAtOffset(off) {
  if (off < 4) return 'magic';
  if (off < 6) return 'version';
  if (off < 8) return 'flags';
  if (off < 16) return 'seed';
  return `config[${off - 16}]`;
}

/**
 * Map a byte offset inside a 32-byte RFC-0006 log record to its field name.
 */
export function recordFieldAtOffset(rel) {
  if (rel < 8) return 'time_us';
  if (rel === 8) return 'kind';
  if (rel === 9) return 'node';
  if (rel === 10) return 'peer';
  if (rel === 11) return 'tag';
  if (rel < 16) return 'aux';
  if (rel < 24) return 'a';
  return 'b';
}

/**
 * Decode a single 32-byte RFC-0006 record at 0-based `eventIndex`.
 */
export function decodeRecord(buf, eventIndex) {
  const off = LOG_HEADER_SIZE + eventIndex * LOG_RECORD_SIZE;
  if (off < LOG_HEADER_SIZE || off + LOG_RECORD_SIZE > buf.length) {
    return null;
  }
  const timeUs = buf.readBigUInt64LE(off);
  const kind = buf.readUInt8(off + 8);
  const node = buf.readUInt8(off + 9);
  const peer = buf.readUInt8(off + 10);
  const tag = buf.readUInt8(off + 11);
  const aux = buf.readUInt32LE(off + 12);
  const a = buf.readBigUInt64LE(off + 16);
  const b = buf.readBigUInt64LE(off + 24);
  return {
    index: eventIndex,
    time_us: timeUs,
    kind,
    kindName: RECORD_KIND_NAMES[kind] ?? `Unknown(${kind})`,
    node,
    peer,
    tag,
    aux,
    a,
    b,
  };
}

/**
 * Format a decoded record as a concise single line for divergence reports.
 */
export function formatDecodedRecord(rec) {
  if (!rec) return '<EOF / truncated>';
  const idx = String(rec.index).padStart(6, ' ');
  const secs = rec.time_us / 1000000n;
  const frac = String(rec.time_us % 1000000n).padStart(6, '0');
  const nodeStr = rec.node === 255 ? '--' : `n${rec.node}`;
  const peerStr = rec.peer === 255 ? '--' : `n${rec.peer}`;
  const kindStr = rec.kindName.padEnd(9, ' ');
  return `${idx}  ${secs}.${frac}s  ${nodeStr}  ${kindStr}  peer=${peerStr} tag=${rec.tag} aux=${rec.aux} a=${rec.a} b=${rec.b}`;
}

/**
 * Compare two binary event logs byte for byte.
 * On divergence, returns exact byte offset, 0-based event index (or header field),
 * differing field name, up to 5 preceding decoded records, and both decoded records.
 */
export function diffLogs(bufA, bufB, { contextCount = 5 } = {}) {
  if (bufA.equals(bufB)) {
    return { equal: true };
  }

  const minLen = Math.min(bufA.length, bufB.length);
  let byteOffset = minLen;
  for (let i = 0; i < minLen; i++) {
    if (bufA[i] !== bufB[i]) {
      byteOffset = i;
      break;
    }
  }

  if (byteOffset < LOG_HEADER_SIZE) {
    return {
      equal: false,
      location: 'header',
      byteOffset,
      field: headerFieldAtOffset(byteOffset),
      lenA: bufA.length,
      lenB: bufB.length,
      hashA: fnv1a64Hex(bufA),
      hashB: fnv1a64Hex(bufB),
    };
  }

  const relTotal = byteOffset - LOG_HEADER_SIZE;
  const eventIndex = Math.floor(relTotal / LOG_RECORD_SIZE);
  const relInRecord = relTotal % LOG_RECORD_SIZE;
  const field = recordFieldAtOffset(relInRecord);

  const startCtx = Math.max(0, eventIndex - contextCount);
  const preceding = [];
  for (let i = startCtx; i < eventIndex; i++) {
    const rec = decodeRecord(bufA, i);
    if (rec) preceding.push(rec);
  }

  const recA = decodeRecord(bufA, eventIndex);
  const recB = decodeRecord(bufB, eventIndex);
  const differingFields = [];
  if (recA && recB) {
    for (const f of ['time_us', 'kind', 'node', 'peer', 'tag', 'aux', 'a', 'b']) {
      if (recA[f] !== recB[f]) differingFields.push(f);
    }
  } else {
    differingFields.push(field);
  }

  return {
    equal: false,
    location: 'record',
    byteOffset,
    eventIndex,
    field,
    differingFields,
    preceding,
    recA,
    recB,
    lenA: bufA.length,
    lenB: bufB.length,
    hashA: fnv1a64Hex(bufA),
    hashB: fnv1a64Hex(bufB),
  };
}

/**
 * Format a human-readable divergence report per RFC-0012#comparison.
 */
export function formatDivergenceReport(key, diff, { nameA = 'lean', nameB = 'native' } = {}) {
  const lines = [];
  if (diff.location === 'header') {
    lines.push(
      `DIVERGENCE [${key}] at header byte ${diff.byteOffset} (field: ${diff.field}): ` +
        `${nameA} len=${diff.lenA} hash=${diff.hashA} vs ${nameB} len=${diff.lenB} hash=${diff.hashB}`,
    );
    return lines.join('\n');
  }

  lines.push(
    `DIVERGENCE [${key}] at event_index=${diff.eventIndex} (field: ${diff.field}, byte=${diff.byteOffset}): ` +
      `${nameA} len=${diff.lenA} hash=${diff.hashA} vs ${nameB} len=${diff.lenB} hash=${diff.hashB}`,
  );
  if (diff.preceding.length > 0) {
    lines.push(`  preceding ${diff.preceding.length} record(s):`);
    for (const rec of diff.preceding) {
      lines.push(`    ${formatDecodedRecord(rec)}`);
    }
  }
  lines.push(`  ${nameA.padEnd(6, ' ')}: ${formatDecodedRecord(diff.recA)}`);
  lines.push(`  ${nameB.padEnd(6, ' ')}: ${formatDecodedRecord(diff.recB)}`);
  return lines.join('\n');
}

/**
 * Format a concise Markdown summary for `$GITHUB_STEP_SUMMARY` (RFC-0016, 05-observability.md).
 */
export function formatMarkdownSummary(summary, { engines, modeLabel, elapsedMs }) {
  const status = summary.failures.length === 0 ? 'PASS' : 'FAIL';
  const lines = [
    `### Conformance (${modeLabel})`,
    '',
    '| Metric | Value |',
    '| --- | --- |',
    `| Status | **${status}** |`,
    `| Engines | \`${engines.join(', ')}\` |`,
    `| Runs matched | ${summary.passed} / ${summary.total} |`,
    `| Failures | ${summary.failures.length} |`,
    `| Wall time | ${elapsedMs} ms |`,
    '',
  ];
  if (summary.failures.length > 0) {
    lines.push('#### First failure', '', '```text', summary.failures[0].message, '```', '');
  }
  return `${lines.join('\n')}\n`;
}

/**
 * Write failing input metadata, report, and each engine's binary log into `failureDir`
 * so a CI failure can be reproduced locally without re-running the campaign.
 */
export function writeFailureArtifacts(failureDir, failure, engines) {
  fs.mkdirSync(failureDir, { recursive: true });
  const inputMeta = {
    key: failure.key,
    kind: failure.kind,
    engines,
    seed: failure.row?.seed ?? null,
    config_b64url: failure.configB64 ?? null,
    reproduce:
      failure.configB64 && failure.row?.seed
        ? `bloodline replay --chaos ${failure.configB64} --seed ${failure.row.seed}`
        : null,
  };
  fs.writeFileSync(path.join(failureDir, 'input.json'), `${JSON.stringify(inputMeta, null, 2)}\n`, 'utf8');
  fs.writeFileSync(path.join(failureDir, 'report.txt'), `${failure.message}\n`, 'utf8');
  if (failure.logs) {
    for (const [eng, buf] of failure.logs.entries()) {
      if (Buffer.isBuffer(buf)) {
        fs.writeFileSync(path.join(failureDir, `${eng}.log`), buf);
      }
    }
  }
}

/**
 * Execute one engine (`lean`, `native`, or `wasm`) for a single run and return its raw log Buffer.
 * Any crash or unexpected exit code throws an Error (never skipped).
 */
export async function runEngineLog(engine, row, { specBin, nativeBin, wasmRunner, tmpDir }) {
  if (engine === 'wasm') {
    if (!wasmRunner) {
      throw new Error('wasm engine requested without a compiled wasmRunner');
    }
    return wasmRunner.run(row);
  }
  const configB64 = row.configB64 ?? encodeSharedConfig(row);
  const safeKey = `${row.profile}_${row.protocol}_${row.nodes}_${row.bug}_${row.seed}`;
  const outFile = path.join(tmpDir, `${engine}_${safeKey}.log`);

  if (engine === 'lean') {
    try {
      await execFileAsync(
        specBin,
        ['trace', '--seed', row.seed, '--config', configB64, '--out', outFile],
        { maxBuffer: 16 * 1024 * 1024 },
      );
    } catch (err) {
      const stderr = String(err.stderr ?? '').trim();
      const code = err.code ?? err.signal ?? 'unknown';
      throw new Error(`lean engine crashed (exit ${code}): ${stderr || err.message}`);
    }
  } else if (engine === 'native') {
    let okExit = false;
    try {
      await execFileAsync(
        nativeBin,
        ['replay', '--chaos', configB64, '--seed', row.seed, '--log', outFile],
        { maxBuffer: 16 * 1024 * 1024 },
      );
      okExit = true;
    } catch (err) {
      // RFC-0013: exit 10 means a violation was found and the log was written cleanly.
      if (err.code === 10) {
        okExit = true;
      } else {
        const stderr = String(err.stderr ?? '').trim();
        const code = err.code ?? err.signal ?? 'unknown';
        throw new Error(`native engine crashed (exit ${code}): ${stderr || err.message}`);
      }
    }
    if (!okExit) {
      throw new Error('native engine did not complete normally');
    }
  } else {
    throw new Error(`unsupported engine '${engine}'`);
  }

  if (!fs.existsSync(outFile)) {
    throw new Error(`${engine} engine exited cleanly but did not write log file '${outFile}'`);
  }
  const bytes = fs.readFileSync(outFile);
  fs.rmSync(outFile, { force: true });
  return bytes;
}

/**
 * Compare a set of runs across `engines` (and optionally against `goldenMap`).
 * Engine crashes are always recorded as hard failures, never skipped.
 */
export async function compareRuns(
  runs,
  {
    engines = ['lean', 'native'],
    runEngineFn,
    goldenMap = null,
    jobs = 1,
  },
) {
  const failures = [];
  let passed = 0;
  let nextIdx = 0;

  async function worker() {
    while (true) {
      const idx = nextIdx++;
      if (idx >= runs.length) return;
      const row = runs[idx];
      const key = runKey(row);
      const configB64 = row.configB64 ?? encodeSharedConfig(row);

      const logs = new Map();
      let crashed = false;

      for (const eng of engines) {
        try {
          const buf = await runEngineFn(eng, row);
          if (!Buffer.isBuffer(buf) || buf.length < LOG_HEADER_SIZE) {
            throw new Error(
              `${eng} engine produced truncated log (${buf ? buf.length : 0} bytes < ${LOG_HEADER_SIZE})`,
            );
          }
          logs.set(eng, buf);
        } catch (err) {
          crashed = true;
          failures.push({
            key,
            kind: 'crash',
            engine: eng,
            row,
            configB64,
            logs,
            message: `CRASH [${key}] (${eng}): ${err.message}`,
          });
        }
      }

      if (crashed) continue;

      const baseEngine = engines[0];
      const baseLog = logs.get(baseEngine);
      let runFailed = false;

      for (let e = 1; e < engines.length; e++) {
        const otherEngine = engines[e];
        const otherLog = logs.get(otherEngine);
        const diff = diffLogs(baseLog, otherLog);
        if (!diff.equal) {
          runFailed = true;
          const extra = row.configB64
            ? `\n  seeds.tsv: ${row.profile}\t${row.protocol}\t${row.nodes}\t${row.bug}\t${row.seed}\n  reproduce: bloodline replay --chaos ${row.configB64} --seed ${row.seed}`
            : '';
          failures.push({
            key,
            kind: 'divergence',
            diff,
            row,
            configB64,
            logs,
            message: formatDivergenceReport(key, diff, { nameA: baseEngine, nameB: otherEngine }) + extra,
          });
        }
      }

      if (!runFailed && goldenMap) {
        if (goldenMap.has(key)) {
          const expectedHash = goldenMap.get(key).traceHash;
          const actualHash = fnv1a64Hex(baseLog);
          if (actualHash !== expectedHash) {
            runFailed = true;
            failures.push({
              key,
              kind: 'golden_mismatch',
              row,
              configB64,
              logs,
              message: `GOLDEN MISMATCH [${key}]: ${baseEngine} hash ${actualHash} != golden.tsv ${expectedHash}`,
            });
          }
        } else if (engines.length === 1) {
          runFailed = true;
          failures.push({
            key,
            kind: 'golden_missing',
            row,
            configB64,
            logs,
            message: `GOLDEN MISSING [${key}]: no golden.tsv entry for single-engine check`,
          });
        }
      }

      if (!runFailed) {
        passed++;
      }
    }
  }

  const workerCount = Math.max(1, Math.min(jobs, runs.length));
  await Promise.all(Array.from({ length: workerCount }, () => worker()));

  return {
    total: runs.length,
    passed,
    failures,
  };
}

export function parseCliArgs(argv) {
  const opts = {
    engines: ['lean', 'native'],
    set: 'shared',
    random: null,
    seed: null,
    maxEvents: DEFAULT_RANDOM_MAX_EVENTS,
    protocol: null,
    update: false,
    jobs: Math.max(1, Math.min(8, os.cpus().length)),
    specBin: null,
    nativeBin: null,
    wasmBin: null,
    summaryFile: process.env.GITHUB_STEP_SUMMARY || null,
    failureDir: null,
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--engines') {
      const raw = argv[++i] ?? '';
      const list = raw.split(',').map((s) => s.trim()).filter(Boolean);
      if (list.length === 0) {
        throw new Error('--engines requires a non-empty comma-separated list (lean, native, wasm)');
      }
      for (const eng of list) {
        if (!SUPPORTED_ENGINES.has(eng)) {
          throw new Error(`unsupported engine '${eng}' (expected: lean, native, wasm)`);
        }
      }
      opts.engines = list;
    } else if (arg === '--set') {
      const val = argv[++i] ?? '';
      if (val !== 'shared') {
        throw new Error(`unsupported seed set '${val}' (expected: shared)`);
      }
      opts.set = val;
    } else if (arg === '--random') {
      const n = Number(argv[++i]);
      if (!Number.isInteger(n) || n < 1) {
        throw new Error('--random requires a positive integer');
      }
      opts.random = n;
    } else if (arg === '--seed') {
      const raw = argv[++i] ?? '';
      if (!/^(0|[1-9][0-9]*)$/.test(raw) || BigInt(raw) > U64_MASK) {
        throw new Error(`invalid --seed '${raw}' (expected unsigned 64-bit integer)`);
      }
      opts.seed = raw;
    } else if (arg === '--max-events') {
      const n = Number(argv[++i]);
      if (!Number.isInteger(n) || n < 1 || n > 10_000_000) {
        throw new Error('--max-events requires an integer in 1..10000000');
      }
      opts.maxEvents = n;
    } else if (arg === '--protocol') {
      const val = argv[++i] ?? '';
      if (!SUPPORTED_PROTOCOLS.has(val)) {
        throw new Error(`unsupported protocol '${val}' (expected: echo, raft, vein)`);
      }
      opts.protocol = val;
    } else if (arg === '--update') {
      opts.update = true;
    } else if (arg === '--jobs') {
      const n = Number(argv[++i]);
      if (!Number.isInteger(n) || n < 1) {
        throw new Error('--jobs requires a positive integer');
      }
      opts.jobs = n;
    } else if (arg === '--spec-bin') {
      opts.specBin = path.resolve(argv[++i] ?? '');
    } else if (arg === '--native-bin') {
      opts.nativeBin = path.resolve(argv[++i] ?? '');
    } else if (arg === '--wasm-bin') {
      opts.wasmBin = path.resolve(argv[++i] ?? '');
    } else if (arg === '--summary-file') {
      opts.summaryFile = path.resolve(argv[++i] ?? '');
    } else if (arg === '--failure-dir') {
      opts.failureDir = path.resolve(argv[++i] ?? '');
    } else {
      throw new Error(`unknown argument '${arg}'`);
    }
  }

  return opts;
}

async function main() {
  const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
  let opts;
  try {
    opts = parseCliArgs(process.argv.slice(2));
  } catch (err) {
    console.error(`error: ${err.message}`);
    process.exit(2);
  }

  const seedsPath = path.join(repoRoot, 'conformance/seeds.tsv');
  const goldenPath = path.join(repoRoot, 'conformance/golden.tsv');
  const specBin = opts.specBin ?? path.join(repoRoot, 'spec/.lake/build/bin/bloodline-spec');

  const allSeeds = parseSeedsTsv(fs.readFileSync(seedsPath, 'utf8'));

  if (opts.update) {
    if (!fs.existsSync(specBin)) {
      console.error(`error: Lean spec binary not found at ${specBin} (run 'cd spec && lake build')`);
      process.exit(1);
    }
    validateSeedMix(allSeeds);
    const regenerated = await generateGolden(allSeeds, { specBin, jobs: opts.jobs });
    validateGoldenResults(allSeeds, regenerated);
    const formatted = formatGoldenTsv(regenerated);
    const tmpGolden = `${goldenPath}.tmp.${process.pid}`;
    fs.writeFileSync(tmpGolden, formatted, 'utf8');
    fs.renameSync(tmpGolden, goldenPath);
    console.log(`ok: updated conformance/golden.tsv (${regenerated.length} runs from Lean)`);
    return;
  }

  let runs;
  let goldenMap = null;
  let modeLabel = `protocol=${opts.protocol ?? 'all'}`;

  if (opts.random !== null) {
    const proto = opts.protocol ?? 'echo';
    const genSeed = opts.seed ?? String((BigInt(Date.now()) << 16n) ^ BigInt(process.pid));
    console.log(`random differential testing: count=${opts.random} seed=${genSeed} protocol=${proto} max_events<=${opts.maxEvents}`);
    runs = generateRandomRuns(opts.random, genSeed, {
      protocol: proto,
      maxEvents: opts.maxEvents,
    });
    modeLabel = `random=${opts.random}, seed=${genSeed}, protocol=${proto}`;
  } else {
    const goldenRows = fs.existsSync(goldenPath)
      ? parseGoldenTsv(fs.readFileSync(goldenPath, 'utf8'))
      : [];
    goldenMap = new Map(goldenRows.map((r) => [runKey(r), r]));

    runs = opts.protocol
      ? allSeeds.filter((r) => r.protocol === opts.protocol)
      : allSeeds;
  }

  if (runs.length === 0) {
    console.error(`error: no runs selected (protocol=${opts.protocol ?? 'all'})`);
    process.exit(2);
  }

  if (opts.engines.includes('lean') && !fs.existsSync(specBin)) {
    console.error(`error: Lean spec binary not found at ${specBin} (run 'cd spec && lake build')`);
    process.exit(1);
  }

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-compare-'));
  let nativeBin = opts.nativeBin;
  let wasmBin = opts.wasmBin;
  let wasmRunner = null;

  try {
    if (opts.engines.includes('native') && !nativeBin) {
      const bloodBin = resolveBloodBin();
      nativeBin = path.join(tmpDir, 'bloodline-native');
      await execFileAsync(bloodBin, ['build', 'bloodline_cli.main', '-o', nativeBin], {
        cwd: repoRoot,
        maxBuffer: 16 * 1024 * 1024,
      });
    }

    if (opts.engines.includes('wasm')) {
      if (!wasmBin) {
        const bloodBin = resolveBloodBin();
        wasmBin = path.join(tmpDir, 'bloodline.wasm');
        await execFileAsync(
          bloodBin,
          ['build', 'bloodline_wasm', '--target', 'wasm32-unknown-unknown', '--emit', 'cdylib', '-o', wasmBin],
          { cwd: repoRoot, env: buildWasmEnv(), maxBuffer: 16 * 1024 * 1024 },
        );
      }
      wasmRunner = await createWasmRunner(fs.readFileSync(wasmBin));
    }

    const startMs = Date.now();
    const summary = await compareRuns(runs, {
      engines: opts.engines,
      goldenMap,
      jobs: opts.jobs,
      runEngineFn: (eng, row) => runEngineLog(eng, row, { specBin, nativeBin, wasmRunner, tmpDir }),
    });
    const elapsedMs = Date.now() - startMs;

    if (opts.summaryFile) {
      fs.appendFileSync(
        opts.summaryFile,
        formatMarkdownSummary(summary, { engines: opts.engines, modeLabel, elapsedMs }),
        'utf8',
      );
    }

    if (summary.failures.length > 0) {
      if (opts.failureDir) {
        writeFailureArtifacts(opts.failureDir, summary.failures[0], opts.engines);
      }
      for (const f of summary.failures) {
        console.error(f.message);
      }
      console.error(
        `FAIL: ${summary.failures.length} failure(s) out of ${summary.total} run(s) (${opts.engines.join(', ')}) in ${elapsedMs}ms`,
      );
      process.exit(1);
    }

    console.log(
      `ok: ${summary.passed}/${summary.total} run(s) matched byte for byte (${opts.engines.join(', ')}, ${modeLabel}) in ${elapsedMs}ms`,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((err) => {
    console.error(`error: ${err.message}`);
    process.exit(1);
  });
}
