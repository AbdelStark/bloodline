import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';

import {
  GOLDEN_HEADER,
  SEEDS_HEADER,
  encodeSharedConfig,
  formatGoldenTsv,
  parseGoldenTsv,
  parseSeedsTsv,
  validateGoldenResults,
  validateSeedMix,
} from './check-golden.mjs';

test('encodeSharedConfig matches checked-in RFC-0006 default Raft fixture when maxEvents=20000', () => {
  const fixturePath = path.resolve(process.cwd(), 'conformance/fixtures/config_default_raft.b64url');
  const expected = fs.readFileSync(fixturePath, 'utf8').trim();
  const actual = encodeSharedConfig({
    profile: 'default',
    protocol: 'raft',
    nodes: 3,
    bug: 'none',
    maxEvents: 20000,
  });
  assert.equal(actual, expected);
  assert.equal(actual.length, 107);
});

test('encodeSharedConfig rejects invalid profile, protocol, bug, and node counts', () => {
  assert.throws(
    () => encodeSharedConfig({ profile: 'extreme', protocol: 'raft', nodes: 3, bug: 'none' }),
    /unknown profile/,
  );
  assert.throws(
    () => encodeSharedConfig({ profile: 'calm', protocol: 'paxos', nodes: 3, bug: 'none' }),
    /unknown protocol/,
  );
  assert.throws(
    () => encodeSharedConfig({ profile: 'storm', protocol: 'echo', nodes: 3, bug: 'VoteAmnesia' }),
    /unknown bug/,
  );
  assert.throws(
    () => encodeSharedConfig({ profile: 'storm', protocol: 'raft', nodes: 4, bug: 'none' }),
    /invalid raft node count/,
  );
  assert.throws(
    () => encodeSharedConfig({ profile: 'storm', protocol: 'echo', nodes: 9, bug: 'none' }),
    /invalid echo node count/,
  );
});

test('parseSeedsTsv parses valid rows and rejects duplicates or malformed inputs', () => {
  const text = [
    '# comment line',
    SEEDS_HEADER,
    'calm\techo\t1\tnone\t1',
    'storm\traft\t3\tVoteAmnesia\t274',
    'default\tvein\t3\tIssueBeforeSync\t4',
  ].join('\n');

  const rows = parseSeedsTsv(text);
  assert.equal(rows.length, 3);
  assert.deepEqual(rows[1], {
    profile: 'storm',
    protocol: 'raft',
    nodes: 3,
    bug: 'VoteAmnesia',
    seed: '274',
  });

  assert.throws(
    () => parseSeedsTsv(`${SEEDS_HEADER}\ncalm\techo\t1\tnone\t1\ncalm\techo\t1\tnone\t1\n`),
    /duplicate run key/,
  );
  assert.throws(
    () => parseSeedsTsv(`${SEEDS_HEADER}\ncalm\techo\t1\tnone\t-5\n`),
    /invalid u64 decimal seed/,
  );
  assert.throws(
    () => parseSeedsTsv('wrong\theader\n'),
    /expected header/,
  );
});

test('parseGoldenTsv and formatGoldenTsv round-trip and reject malformed rows', () => {
  const rows = [
    {
      profile: 'calm',
      protocol: 'echo',
      nodes: 1,
      bug: 'none',
      seed: '1',
      traceHash: '0123456789abcdef',
      records: 12000,
      endReason: 'budget',
      violationKind: 0,
    },
    {
      profile: 'storm',
      protocol: 'vein',
      nodes: 3,
      bug: 'IssueBeforeSync',
      seed: '4',
      traceHash: 'fedcba9876543210',
      records: 672,
      endReason: 'violation',
      violationKind: 7,
    },
  ];

  const formatted = formatGoldenTsv(rows);
  assert.ok(formatted.startsWith(`${GOLDEN_HEADER}\n`));
  assert.deepEqual(parseGoldenTsv(formatted), rows);

  assert.throws(
    () => parseGoldenTsv(`${GOLDEN_HEADER}\ncalm\techo\t1\tnone\t1\tBADHASH\t10\tbudget\t0\n`),
    /invalid trace_hash/,
  );
  assert.throws(
    () => parseGoldenTsv(`${GOLDEN_HEADER}\ncalm\techo\t1\tnone\t1\t0123456789abcdef\t10\tcrash\t0\n`),
    /invalid end_reason/,
  );
});

function makeSyntheticSharedSet() {
  const seeds = [];
  const golden = [];
  const push = (profile, protocol, nodes, bug, seed, endReason, violationKind) => {
    seeds.push({ profile, protocol, nodes, bug, seed: String(seed) });
    golden.push({
      profile,
      protocol,
      nodes,
      bug,
      seed: String(seed),
      traceHash: '0123456789abcdef',
      records: 1000,
      endReason,
      violationKind,
    });
  };

  // Cover all required combos and profiles
  push('calm', 'echo', 1, 'none', 1, 'budget', 0);
  push('default', 'echo', 3, 'none', 2, 'budget', 0);
  push('storm', 'echo', 8, 'none', 3, 'budget', 0);
  push('calm', 'raft', 3, 'none', 4, 'budget', 0);
  push('default', 'raft', 5, 'none', 5, 'budget', 0);
  push('calm', 'vein', 1, 'none', 6, 'budget', 0);
  push('storm', 'vein', 3, 'none', 7, 'budget', 0);

  // 8 each of the 3 bug modes
  for (let i = 1; i <= 8; i++) push('storm', 'raft', 3, 'VoteAmnesia', 100 + i, 'violation', 1);
  for (let i = 1; i <= 8; i++) push('storm', 'raft', 3, 'AckBeforeFsync', 200 + i, 'violation', 4);
  for (let i = 1; i <= 8; i++) push('storm', 'vein', 3, 'IssueBeforeSync', 300 + i, 'violation', 7);

  // Fill remainder to 256
  let seed = 1000;
  while (seeds.length < 256) {
    push('default', 'vein', 1, 'none', seed++, 'budget', 0);
  }
  return { seeds, golden };
}

test('validateSeedMix and validateGoldenResults accept a valid 256-run set', () => {
  const { seeds, golden } = makeSyntheticSharedSet();
  assert.equal(validateSeedMix(seeds).ok, true);
  const res = validateGoldenResults(seeds, golden);
  assert.equal(res.ok, true);
  assert.deepEqual(res.violationCounts, {
    VoteAmnesia: 8,
    AckBeforeFsync: 8,
    IssueBeforeSync: 8,
  });
});

test('validateGoldenResults rejects violations on clean runs and unexpected bug violation kinds', () => {
  const { seeds, golden } = makeSyntheticSharedSet();
  golden[0].endReason = 'violation';
  golden[0].violationKind = 1;
  const cleanFail = validateGoldenResults(seeds, golden);
  assert.equal(cleanFail.ok, false);
  assert.match(cleanFail.errors[0], /non-bug run ended in violation/);

  const { seeds: seeds2, golden: golden2 } = makeSyntheticSharedSet();
  // Change a VoteAmnesia run to MalformedObservation (15)
  const vaIdx = golden2.findIndex((g) => g.bug === 'VoteAmnesia');
  golden2[vaIdx].violationKind = 15;
  const bugFail = validateGoldenResults(seeds2, golden2);
  assert.equal(bugFail.ok, false);
  assert.match(bugFail.errors[0], /did not end in expected violation/);
});
