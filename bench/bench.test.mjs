import assert from 'node:assert/strict';
import test from 'node:test';
import {
  collectRunnerInfo,
  combineTraceHashes,
  computeQuartiles,
  hex64,
  validateBenchDoc,
} from './wasm.mjs';

test('computeQuartiles matches linear interpolation on odd, even, equal, and single vectors', () => {
  const odd = computeQuartiles([40, 10, 50, 20, 30]);
  assert.equal(odd.q1, 20);
  assert.equal(odd.median, 30);
  assert.equal(odd.q3, 40);

  const even = computeQuartiles([30, 10, 40, 20]);
  assert.equal(even.q1, 17.5);
  assert.equal(even.median, 25);
  assert.equal(even.q3, 32.5);

  const equal = computeQuartiles([7, 7, 7, 7]);
  assert.deepEqual(equal, { q1: 7, median: 7, q3: 7 });

  const single = computeQuartiles([42]);
  assert.deepEqual(single, { q1: 42, median: 42, q3: 42 });
});

test('combineTraceHashes is deterministic and order-sensitive', () => {
  const h1 = combineTraceHashes([1n, 2n, 3n]);
  const h2 = combineTraceHashes([1n, 2n, 3n]);
  const h3 = combineTraceHashes([3n, 2n, 1n]);
  assert.equal(h1, h2);
  assert.notEqual(h1, h3);
  assert.equal(hex64(h1).length, 16);
});

test('collectRunnerInfo omits hostname and username (RED-4) and validateBenchDoc enforces schema', () => {
  const runner = collectRunnerInfo();
  assert.equal('hostname' in runner, false);
  assert.equal('host' in runner, false);
  assert.equal('username' in runner, false);
  assert.equal('user' in runner, false);

  const valid = {
    schema: 'bloodline.bench/1',
    engine_version: '0.1.0',
    commit: '0123456789abcdef0123456789abcdef01234567',
    toolchain: '0.0.28',
    timestamp: '2026-12-30T12:00:00Z',
    runner,
    results: [
      {
        workload: 'raft3-default',
        target: 'native',
        metric: 'events_per_sec',
        unit: '1/s',
        samples: 15,
        median: 500000,
        q1: 480000,
        q3: 520000,
        trace_hash: '0123456789abcdef',
      },
    ],
  };
  assert.deepEqual(validateBenchDoc(valid), []);

  const leaked = { ...valid, runner: { ...runner, hostname: 'my-laptop' } };
  assert.ok(validateBenchDoc(leaked).some((e) => e.includes('RED-4')));

  const badSchema = { ...valid, schema: 'bloodline.bench/99' };
  assert.ok(validateBenchDoc(badSchema).length > 0);
});
