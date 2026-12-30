import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  MAX_WASM_GZIP_BYTES,
  compareBenchDocs,
  formatComparisonMarkdown,
} from './compare.mjs';

const BASELINE_PATH = path.resolve(path.dirname(fileURLToPath(import.meta.url)), 'baseline.json');

function makeDoc({
  cpu = 'AMD EPYC 7763',
  eps = { median: 1_000_000, q1: 950_000, q3: 1_050_000 },
  hash = '0123456789abcdef',
  wasmGzip = 100_000,
} = {}) {
  return {
    schema: 'bloodline.bench/1',
    engine_version: '0.1.0',
    commit: '0123456789abcdef0123456789abcdef01234567',
    toolchain: '0.0.28',
    timestamp: '2026-12-30T12:00:00Z',
    runner: { os: 'linux', arch: 'x86_64', cpu, cores: 4, ci: true },
    results: [
      {
        workload: 'raft3-default',
        target: 'native',
        metric: 'events_per_sec',
        unit: '1/s',
        samples: 15,
        median: eps.median,
        q1: eps.q1,
        q3: eps.q3,
        trace_hash: hash,
      },
      {
        workload: 'module',
        target: 'wasm',
        metric: 'wasm_gzip_bytes',
        unit: 'B',
        samples: 1,
        median: wasmGzip,
        q1: wasmGzip,
        q3: wasmGzip,
        trace_hash: 'fedcba9876543210',
      },
    ],
  };
}

test('compareBenchDocs passes cleanly on identical baseline and current documents', () => {
  const base = makeDoc();
  const cur = makeDoc();
  const res = compareBenchDocs(base, cur);
  assert.equal(res.ok, true);
  assert.equal(res.warnings.length, 0);
  assert.equal(res.hardFailures.length, 0);
  assert.ok(formatComparisonMarkdown(base, cur, res).includes('## Benchmark comparison'));
});

test('compareBenchDocs hard-fails when wasm_gzip_bytes exceeds 204,800', () => {
  const base = makeDoc({ wasmGzip: 100_000 });
  const cur = makeDoc({ wasmGzip: MAX_WASM_GZIP_BYTES + 1 });
  const res = compareBenchDocs(base, cur);
  assert.equal(res.ok, false);
  assert.equal(res.hardFailures.length, 1);
  assert.ok(res.hardFailures[0].includes('204800'));
});

test('compareBenchDocs warns when wasm_gzip_bytes grows by > 10% within hard gate', () => {
  const base = makeDoc({ wasmGzip: 100_000 });
  const cur = makeDoc({ wasmGzip: 115_000 });
  const res = compareBenchDocs(base, cur);
  assert.equal(res.ok, true);
  assert.equal(res.warnings.length, 1);
  assert.ok(res.warnings[0].includes('wasm_gzip_bytes'));
});

test('compareBenchDocs warns on >20% throughput drop with non-overlapping IQRs, ignores noisy overlapping IQRs', () => {
  const base = makeDoc({ eps: { median: 1_000_000, q1: 950_000, q3: 1_050_000 } });

  // True regression: -30% median AND cur.q3 (750k) < base.q1 (950k).
  const reg = makeDoc({ eps: { median: 700_000, q1: 680_000, q3: 750_000 } });
  const resReg = compareBenchDocs(base, reg);
  assert.equal(resReg.ok, true);
  assert.equal(resReg.warnings.length, 1);
  assert.ok(resReg.warnings[0].includes('non-overlapping IQRs'));

  // Noisy run: -25% median BUT cur.q3 (980k) >= base.q1 (950k) -> overlapping IQR, no warning.
  const noisy = makeDoc({ eps: { median: 750_000, q1: 600_000, q3: 980_000 } });
  const resNoisy = compareBenchDocs(base, noisy);
  assert.equal(resNoisy.ok, true);
  assert.equal(resNoisy.warnings.length, 0);
});

test('compareBenchDocs refuses comparison with warning when trace_hash differs', () => {
  const base = makeDoc({ hash: '0123456789abcdef' });
  const cur = makeDoc({ hash: 'aaaaaaaaaaaaaaaa' });
  const res = compareBenchDocs(base, cur);
  assert.equal(res.ok, true);
  assert.equal(res.warnings.length, 1);
  assert.ok(res.warnings[0].includes('trace_hash'));
  assert.equal(res.rows[0].status, 'HASH_MISMATCH');
});

test('compareBenchDocs skips throughput comparison with note when CPU model differs', () => {
  const base = makeDoc({ cpu: 'AMD EPYC 7763' });
  const cur = makeDoc({
    cpu: 'Apple M4 Max',
    eps: { median: 500_000, q1: 480_000, q3: 520_000 },
  });
  const res = compareBenchDocs(base, cur);
  assert.equal(res.ok, true);
  assert.equal(res.sameCpu, false);
  assert.equal(res.warnings.length, 0);
  assert.equal(res.notes.length, 1);
  assert.equal(res.rows[0].status, 'SKIP_CPU');
});

test('checked-in bench/baseline.json meets every rebased floor in docs/spec/08-performance-budget.md', () => {
  const baseline = JSON.parse(fs.readFileSync(BASELINE_PATH, 'utf8'));
  const byKey = new Map(baseline.results.map((r) => [`${r.workload}|${r.target}|${r.metric}`, r]));

  assert.ok(byKey.get('raft3-default|native|events_per_sec').median >= 200_000);
  assert.ok(byKey.get('raft5-storm|native|events_per_sec').median >= 100_000);
  assert.ok(byKey.get('raft3-default|wasm|events_per_sec').median >= 50_000);
  assert.ok(byKey.get('raft3-calm|native|sim_hours_per_sec').median >= 0.1);
  assert.ok(byKey.get('raft3-default|native|peak_heap_bytes_per_node').median <= 24 * 1024 * 1024);
  assert.ok(byKey.get('shrink-vote-amnesia|native|shrink_ms').median <= 60_000);
  assert.ok(byKey.get('shrink-ack-before-fsync|native|shrink_ms').median <= 60_000);
  assert.ok(byKey.get('module|wasm|wasm_gzip_bytes').median <= MAX_WASM_GZIP_BYTES);
});
