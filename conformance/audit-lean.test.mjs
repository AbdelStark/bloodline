import assert from 'node:assert/strict';
import test from 'node:test';

import { parseAuditOutput } from './audit-lean.mjs';

test('accepts theorems with no axioms or only propext, Classical.choice, Quot.sound', () => {
  const stdout = [
    "'Bloodline.Audit.package_builds' does not depend on any axioms",
    "'Bloodline.Proofs.Disk.crash_preserves_synced' depends on axioms: [propext, Classical.choice, Quot.sound]",
  ].join('\n');

  const result = parseAuditOutput(stdout);
  assert.equal(result.ok, true);
  assert.equal(result.checked.length, 2);
  assert.deepEqual(result.violations, []);
});

test('rejects sorryAx in a listed theorem', () => {
  const stdout = [
    "'Bloodline.Audit.package_builds' does not depend on any axioms",
    "'Bloodline.Proofs.Raft.election_safety' depends on axioms: [propext, sorryAx]",
  ].join('\n');

  const result = parseAuditOutput(stdout);
  assert.equal(result.ok, false);
  assert.equal(result.violations.length, 1);
  assert.equal(result.violations[0].theorem, 'Bloodline.Proofs.Raft.election_safety');
  assert.deepEqual(result.violations[0].disallowed, ['sorryAx']);
});

test('rejects custom axioms and compiler-trusted reductions', () => {
  const stdout = [
    "'Bloodline.Proofs.Bad.t1' depends on axioms: [Lean.ofReduceBool, Lean.trustCompiler]",
    "'Bloodline.Proofs.Bad.t2' depends on axioms: [MyCustomAxiom]",
  ].join('\n');

  const result = parseAuditOutput(stdout);
  assert.equal(result.ok, false);
  assert.equal(result.violations.length, 2);
  assert.deepEqual(result.violations[0].disallowed, ['Lean.ofReduceBool', 'Lean.trustCompiler']);
  assert.deepEqual(result.violations[1].disallowed, ['MyCustomAxiom']);
});

test('rejects empty audit output (vacuous Audit.lean)', () => {
  const result = parseAuditOutput('');
  assert.equal(result.ok, false);
  assert.equal(result.checked.length, 0);
  assert.match(result.violations[0].reason, /no `#print axioms` entries/);
});
