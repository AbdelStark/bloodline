import assert from 'node:assert/strict';
import test from 'node:test';

import {
  checkIsolation,
  formatIsolationFailure,
  isImplementationPath,
  isOraclePath,
} from './isolation.mjs';

test('path classifiers match RFC-0012 oracle and implementation sets', () => {
  assert.equal(isOraclePath('spec/Bloodline/Disk.lean'), true);
  assert.equal(isOraclePath('conformance/golden.tsv'), true);
  assert.equal(isOraclePath('conformance/seeds.tsv'), true);
  assert.equal(isOraclePath('conformance/fixtures/config.hex'), true);
  assert.equal(isOraclePath('docs/rfcs/RFC-0012-conformance-and-change-isolation.md'), true);
  assert.equal(isOraclePath('conformance/gates.mjs'), false);
  assert.equal(isOraclePath('docs/spec/01-architecture.md'), false);

  assert.equal(isImplementationPath('core/effects.blood'), true);
  assert.equal(isImplementationPath('examples/raft/node.blood'), true);
  assert.equal(isImplementationPath('wasm/lib.blood'), true);
  assert.equal(isImplementationPath('cli/lib.blood'), false);
  assert.equal(isImplementationPath('live/lib.blood'), false);
});

test('passes when only oracle paths change', () => {
  const result = checkIsolation([
    'spec/Bloodline/Disk.lean',
    'conformance/golden.tsv',
    'docs/rfcs/RFC-0004-crash-consistent-disk.md',
  ]);
  assert.equal(result.ok, true);
  assert.equal(result.oracle.length, 3);
  assert.equal(result.implementation.length, 0);
});

test('passes when only implementation paths change', () => {
  const result = checkIsolation([
    'core/sim/disk.blood',
    'examples/raft/lib.blood',
    'wasm/lib.blood',
    'cli/lib.blood',
  ]);
  assert.equal(result.ok, true);
  assert.equal(result.oracle.length, 0);
  assert.equal(result.implementation.length, 3);
});

test('fails when both oracle and implementation paths change without spec-change label', () => {
  const result = checkIsolation(
    [
      'spec/Bloodline/Disk.lean',
      'conformance/seeds.tsv',
      'core/sim/disk.blood',
      'wasm/lib.blood',
    ],
    ['area:core'],
  );
  assert.equal(result.ok, false);
  assert.deepEqual(result.oracle, ['conformance/seeds.tsv', 'spec/Bloodline/Disk.lean']);
  assert.deepEqual(result.implementation, ['core/sim/disk.blood', 'wasm/lib.blood']);

  const msg = formatIsolationFailure(result);
  assert.match(msg, /Oracle paths:/);
  assert.match(msg, /spec\/Bloodline\/Disk\.lean/);
  assert.match(msg, /conformance\/seeds\.tsv/);
  assert.match(msg, /Implementation paths:/);
  assert.match(msg, /core\/sim\/disk\.blood/);
  assert.match(msg, /wasm\/lib\.blood/);
  assert.match(msg, /spec-change/);
});

test('passes when both oracle and implementation paths change with spec-change label', () => {
  const result = checkIsolation(
    ['docs/rfcs/RFC-0001-effect-boundary.md', 'core/effects.blood'],
    ['priority:p0', 'spec-change'],
  );
  assert.equal(result.ok, true);
  assert.equal(result.hasSpecChangeLabel, true);
  assert.equal(result.oracle.length, 1);
  assert.equal(result.implementation.length, 1);
});
