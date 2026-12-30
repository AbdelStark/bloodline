#!/usr/bin/env node
// Freestanding WebAssembly module smoke and contract verifier (RFC-0014, RFC-0015).
// Checks empty import list, gzip-9 size <= 204,800 bytes, bl_abi_version, bl_profile,
// bl_run status codes (0, 1, 2 + exact-size retry matching Lean golden hash), and
// trap re-entry refusal.
// Zero external dependencies; Node.js 24 built-ins only.

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import zlib from 'node:zlib';
import { fnv1a64Hex } from './compare.mjs';
import { resolveBloodBin } from './compile_fail.mjs';

export const MAX_WASM_GZIP_BYTES = 204_800;

function unpackStatus(packed) {
  return Number(BigInt.asUintN(64, packed) >> 32n);
}

function unpackLen(packed) {
  return Number(BigInt.asUintN(64, packed) & 0xffffffffn);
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
 * Run all RFC-0014 / RFC-0015 checks against a compiled wasm module buffer.
 */
export async function verifyWasmModule(wasmBytes) {
  const gzipSize = zlib.gzipSync(wasmBytes, { level: 9 }).length;
  assert.ok(
    gzipSize <= MAX_WASM_GZIP_BYTES,
    `gzip -9 wasm size ${gzipSize} exceeds budget ${MAX_WASM_GZIP_BYTES}`,
  );

  const mod = await WebAssembly.compile(wasmBytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(
    imports.length,
    0,
    `expected freestanding wasm module with 0 imports, found ${imports.length}: ${imports.map((i) => `${i.module}.${i.name}`).join(', ')}`,
  );

  const { exports } = await WebAssembly.instantiate(mod, {});
  exports.__wasm_call_ctors?.();

  // 1. ABI version.
  assert.equal(exports.bl_abi_version(), 1, 'bl_abi_version must return 1');

  // Helper for linear memory alloc/free (`blood_alloc(n, align) >>> 0`, `blood_free(p, n)`).
  const alloc = (n) => {
    const ptr = exports.blood_alloc(n, 16) >>> 0;
    assert.ok(ptr !== 0, `blood_alloc(${n}, 16) returned null`);
    return ptr;
  };
  const free = (ptr, n) => exports.blood_free(ptr, n);

  // 2. bl_profile: valid, unknown protocol, unknown profile, short buffer.
  const cfgPtr = alloc(80);
  try {
    const rOk = exports.bl_profile(3, 1, cfgPtr, 80);
    assert.equal(unpackStatus(rOk), 0, 'bl_profile(echo, default) status');
    assert.equal(unpackLen(rOk), 80, 'bl_profile(echo, default) length');

    const rBadProto = exports.bl_profile(99, 1, cfgPtr, 80);
    assert.equal(unpackStatus(rBadProto), 1, 'bl_profile unknown protocol status');
    assert.equal(unpackLen(rBadProto), 1, 'bl_profile unknown protocol offset');

    const rBadProf = exports.bl_profile(3, 99, cfgPtr, 80);
    assert.equal(unpackStatus(rBadProf), 1, 'bl_profile unknown profile status');
    assert.equal(unpackLen(rBadProf), 0, 'bl_profile unknown profile offset');

    const rShort = exports.bl_profile(1, 0, cfgPtr, 16);
    assert.equal(unpackStatus(rShort), 2, 'bl_profile short buffer status');
    assert.equal(unpackLen(rShort), 80, 'bl_profile short buffer needed bytes');

    // Patch max_events (offset 4, u32 LE) to 5,000 for golden comparison.
    const cfgView = new DataView(exports.memory.buffer, cfgPtr, 80);
    cfgView.setUint32(4, 5000, true);

    // 3. bl_run: invalid config length -> status 1, offset 0.
    const smallOutPtr = alloc(32);
    try {
      const rBadLen = exports.bl_run(3n, cfgPtr, 10, smallOutPtr, 32);
      assert.equal(unpackStatus(rBadLen), 1, 'bl_run short config status');
      assert.equal(unpackLen(rBadLen), 0, 'bl_run short config offset');

      // Invalid drop_ppm (offset 20) -> status 1, offset 20.
      const badCfgPtr = alloc(80);
      try {
        new Uint8Array(exports.memory.buffer, badCfgPtr, 80).set(
          new Uint8Array(exports.memory.buffer, cfgPtr, 80),
        );
        new DataView(exports.memory.buffer, badCfgPtr, 80).setUint32(20, 2_000_000, true);
        const rBadDrop = exports.bl_run(3n, badCfgPtr, 80, smallOutPtr, 32);
        assert.equal(unpackStatus(rBadDrop), 1, 'bl_run invalid drop_ppm status');
        assert.equal(unpackLen(rBadDrop), 20, 'bl_run invalid drop_ppm offset');
      } finally {
        free(badCfgPtr, 80);
      }

      // Buffer too small -> status 2 with exact needed bytes.
      const rTooSmall = exports.bl_run(3n, cfgPtr, 80, smallOutPtr, 32);
      assert.equal(unpackStatus(rTooSmall), 2, 'bl_run too-small buffer status');
      const needed = unpackLen(rTooSmall);
      assert.ok(needed > 96, `expected needed > 96, got ${needed}`);

      // Exact-size retry -> status 0, exact byte length, matches Lean golden hash.
      const exactOutPtr = alloc(needed);
      try {
        const rRunOk = exports.bl_run(3n, cfgPtr, 80, exactOutPtr, needed);
        assert.equal(unpackStatus(rRunOk), 0, 'bl_run exact-size retry status');
        assert.equal(unpackLen(rRunOk), needed, 'bl_run exact-size retry length');

        const logCopy = Buffer.from(
          new Uint8Array(exports.memory.buffer, exactOutPtr, needed),
        );
        const hash = fnv1a64Hex(logCopy);
        assert.equal(
          hash,
          'a11f30d4e05bfedc',
          `wasm Echo seed 3 trace hash mismatch: got ${hash}`,
        );
      } finally {
        free(exactOutPtr, needed);
      }
    } finally {
      free(smallOutPtr, 32);
    }
  } finally {
    free(cfgPtr, 80);
  }

  // 4. Trapped instance refuses re-entry; fresh replacement instance succeeds.
  const { exports: trapped } = await WebAssembly.instantiate(mod, {});
  trapped.__wasm_call_ctors?.();
  const reentryPtr = trapped.blood_alloc(80, 16) >>> 0;
  assert.ok(reentryPtr !== 0, 'pre-trap blood_alloc(80, 16) must succeed');
  assert.throws(
    () => trapped.bl_profile(3, 1, 0x7ffffff0, 80),
    WebAssembly.RuntimeError,
    'out-of-bounds pointer must trap',
  );
  assert.throws(
    () => trapped.blood_alloc(80, 16),
    WebAssembly.RuntimeError,
    'trapped instance must refuse blood_alloc re-entry',
  );
  assert.throws(
    () => trapped.bl_profile(3, 1, reentryPtr, 80),
    WebAssembly.RuntimeError,
    'trapped instance must refuse bl_profile re-entry',
  );

  // Replacement instance from the same compiled module works cleanly.
  const { exports: fresh } = await WebAssembly.instantiate(mod, {});
  fresh.__wasm_call_ctors?.();
  const freshPtr = fresh.blood_alloc(80, 16) >>> 0;
  assert.ok(freshPtr !== 0, 'replacement instance blood_alloc must succeed');
  try {
    const rFresh = fresh.bl_profile(3, 1, freshPtr, 80);
    assert.equal(unpackStatus(rFresh), 0, 'replacement instance must succeed');
  } finally {
    fresh.blood_free(freshPtr, 80);
  }

  return {
    rawBytes: wasmBytes.length,
    gzipBytes: gzipSize,
    imports: imports.length,
  };
}

/**
 * Format a concise Markdown summary for `$GITHUB_STEP_SUMMARY` (RFC-0015, RFC-0016).
 */
export function formatWasmSummary(stats) {
  const pct = ((stats.gzipBytes / MAX_WASM_GZIP_BYTES) * 100).toFixed(1);
  return [
    '### WebAssembly module',
    '',
    '| Metric | Value |',
    '| --- | --- |',
    `| Status | **PASS** |`,
    `| Imports | ${stats.imports} (required: 0) |`,
    `| Raw size | ${stats.rawBytes} B |`,
    `| Gzip-9 size | ${stats.gzipBytes} B / ${MAX_WASM_GZIP_BYTES} B (${pct}%) |`,
    '',
    '',
  ].join('\n');
}

async function main() {
  const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
  const argPath = process.argv[2];
  let tmpDir = null;
  let wasmPath = argPath ? path.resolve(argPath) : null;

  try {
    if (!wasmPath) {
      tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-wasm-smoke-'));
      wasmPath = path.join(tmpDir, 'bloodline.wasm');
      const bloodBin = resolveBloodBin();
      execFileSync(
        bloodBin,
        ['build', 'bloodline_wasm', '--target', 'wasm32-unknown-unknown', '--emit', 'cdylib', '-o', wasmPath],
        { cwd: repoRoot, env: buildWasmEnv(), stdio: 'inherit' },
      );
    }

    const wasmBytes = fs.readFileSync(wasmPath);
    const stats = await verifyWasmModule(wasmBytes);
    if (process.env.GITHUB_STEP_SUMMARY) {
      fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY, formatWasmSummary(stats), 'utf8');
    }
    console.log(
      `ok: wasm smoke passed (imports=${stats.imports}, raw=${stats.rawBytes}B, gzip=${stats.gzipBytes}B / ${MAX_WASM_GZIP_BYTES}B)`,
    );
  } finally {
    if (tmpDir) {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((err) => {
    console.error(`FAIL: ${err.message}`);
    process.exit(1);
  });
}
