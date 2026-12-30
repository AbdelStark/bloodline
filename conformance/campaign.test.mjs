import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import {
  analyzeVacuityLog,
  analyzeVeinVacuityLog,
  checkShrinkThresholds,
  checkVacuityTotals,
  checkVeinVacuityTotals,
  formatSummaryMarkdown,
  parseCampaignArgs,
  runCampaign,
} from './campaign.mjs';

function makeEventLog(records) {
  const buf = Buffer.alloc(96 + records.length * 32);
  buf.write('BLDLOG01', 0, 'ascii');
  for (let i = 0; i < records.length; i++) {
    const off = 96 + i * 32;
    const r = records[i];
    buf.writeBigUInt64LE(BigInt(r.time_us ?? 0), off);
    buf.writeUInt8(r.kind ?? 0, off + 8);
    buf.writeUInt8(r.node ?? 255, off + 9);
    buf.writeUInt8(r.peer ?? 255, off + 10);
    buf.writeUInt8(r.tag ?? 0, off + 11);
    buf.writeUInt32LE(r.aux ?? 0, off + 12);
  }
  return buf;
}

function makeFakeCli(dir) {
  const scriptPath = path.join(dir, 'fake-bloodline');
  const code = `#!/usr/bin/env node
const fs = require('node:fs');
const args = process.argv.slice(2);
const cmd = args[0];
const get = (flag) => {
  const idx = args.indexOf(flag);
  return idx >= 0 ? args[idx + 1] : null;
};

function makeLog(records) {
  const buf = Buffer.alloc(96 + records.length * 32);
  buf.write('BLDLOG01', 0, 'ascii');
  for (let i = 0; i < records.length; i++) {
    const off = 96 + i * 32;
    const r = records[i];
    buf.writeBigUInt64LE(BigInt(r.time_us || 0), off);
    buf.writeUInt8(r.kind || 0, off + 8);
    buf.writeUInt8(r.node ?? 255, off + 9);
    buf.writeUInt8(r.peer ?? 255, off + 10);
    buf.writeUInt8(r.tag || 0, off + 11);
    buf.writeUInt32LE(r.aux || 0, off + 12);
  }
  return buf;
}

if (cmd === 'run') {
  const bug = get('--bug');
  const seeds = get('--seeds') || '1:10';
  const count = seeds.split(':')[1] || '10';
  if (bug) {
    const viol =
      bug === 'vote-amnesia'
        ? { kind: 1, name: 'TwoLeaders' }
        : bug === 'issue-before-sync'
          ? { kind: 7, name: 'IndexReused' }
          : { kind: 4, name: 'CommittedEntryLost' };
    console.log(JSON.stringify({
      schema: 'bloodline.run/1',
      seeds: { start: '1', count, completed: '6' },
      failures: [{ seed: '6', ...viol, event_index: 100, time_us: '1000', trace_hash: 'deadbeef' }],
      events: '1000',
      elapsed_ms: 5,
    }));
    process.exit(10);
  }
  console.log(JSON.stringify({
    schema: 'bloodline.run/1',
    seeds: { start: '1', count, completed: count },
    failures: [],
    events: String(Number(count) * 20000),
    elapsed_ms: 5,
  }));
  process.exit(0);
}

if (cmd === 'replay') {
  const planPath = get('--plan');
  if (planPath) {
    const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
    console.log(JSON.stringify({ schema: 'bloodline.run/1', failures: [plan.violation] }));
    process.exit(10);
  }
  const protocol = get('--protocol') || 'raft';
  const profile = get('--profile') || 'default';
  const logPath = get('--log');
  const recs = protocol === 'vein'
    ? [
        { time_us: 100, kind: 13, node: 0, tag: 8, aux: 1 },
        { time_us: 200, kind: 3, node: 0, tag: 0, aux: 1 },
        { time_us: 300, kind: 13, node: 0, tag: 8, aux: 2 },
        { time_us: 400, kind: 13, node: 0, tag: 9, aux: 3 },
      ]
    : profile === 'calm'
    ? [{ time_us: 100, kind: 13, node: 0, tag: 7, aux: 1 }]
    : [
        { time_us: 100, kind: 13, node: 0, tag: 1, aux: 1 },
        { time_us: 200, kind: 3, node: 0, tag: 0, aux: 1 },
        { time_us: 300, kind: 13, node: 1, tag: 1, aux: 2 },
        { time_us: 400, kind: 13, node: 2, tag: 4, aux: 0 },
        { time_us: 500, kind: 13, node: 1, tag: 7, aux: 1 },
        { time_us: 600, kind: 6, node: 1, peer: 2, aux: 17 },
        { time_us: 700, kind: 16, node: 255, tag: 0, aux: 0 },
      ];
  if (logPath) fs.writeFileSync(logPath, makeLog(recs));
  process.exit(0);
}

if (cmd === 'shrink') {
  const bug = get('--bug');
  const out = get('--out');
  const viol =
    bug === 'vote-amnesia'
      ? { kind: 1, name: 'TwoLeaders', event_index: 500 }
      : bug === 'issue-before-sync'
        ? { kind: 7, name: 'IndexReused', event_index: 200 }
        : { kind: 4, name: 'CommittedEntryLost', event_index: 500 };
  const faults = bug === 'issue-before-sync' ? ['1', '2'] : ['1', '2', '3', '4', '5'];
  const plan = {
    schema: 'bloodline.plan/1',
    seed: get('--seed') || '6',
    config: 'AA',
    faults,
    violation: viol,
    minimal: true,
    runs: 50,
    trace_hash: '0123456789abcdef',
  };
  if (out) fs.writeFileSync(out, JSON.stringify(plan));
  console.log(JSON.stringify(plan));
  process.exit(10);
}

process.exit(2);
`;
  fs.writeFileSync(scriptPath, code, { mode: 0o755 });
  return scriptPath;
}

test('analyzeVacuityLog detects all four RFC-0009 situations and rejects empty/calm logs', () => {
  const rich = makeEventLog([
    { time_us: 100, kind: 13, node: 0, tag: 1, aux: 1 }, // LeaderElected term 1
    { time_us: 200, kind: 3, node: 0, tag: 0, aux: 1 },  // Crash leader 0
    { time_us: 300, kind: 13, node: 1, tag: 1, aux: 2 }, // LeaderElected term 2
    { time_us: 400, kind: 13, node: 2, tag: 4, aux: 0 }, // LogTruncated
    { time_us: 500, kind: 13, node: 1, tag: 7, aux: 1 }, // ReadServed
    // Replied RequestVote (NOT withheld):
    { time_us: 600, kind: 6, node: 1, peer: 0, aux: 17 },
    { time_us: 600, kind: 4, node: 1, peer: 0, aux: 6 },
    // Withheld RequestVote (no VoteReply, no Crash):
    { time_us: 700, kind: 6, node: 1, peer: 2, aux: 17 },
    { time_us: 800, kind: 16, node: 255, tag: 0, aux: 0 },
  ]);
  const counts = analyzeVacuityLog(rich);
  assert.deepEqual(counts, {
    leaderChangeAfterCrash: 1,
    truncations: 1,
    readsServed: 1,
    withheldVotes: 1,
  });
  assert.equal(checkVacuityTotals(counts).ok, true);

  const calm = makeEventLog([{ time_us: 100, kind: 13, node: 0, tag: 7, aux: 1 }]);
  const calmCounts = analyzeVacuityLog(calm);
  const verdict = checkVacuityTotals(calmCounts);
  assert.equal(verdict.ok, false);
  assert.deepEqual(verdict.missing, ['leaderChangeAfterCrash', 'truncations', 'withheldVotes']);
});

test('checkShrinkThresholds enforces OQ-2 limits and minimal=true', () => {
  const spec = { maxFaults: 20, maxRuns: 2_000, expectedViolation: 'CommittedEntryLost' };
  assert.equal(
    checkShrinkThresholds(
      { minimal: true, faults: ['1', '2', '3'], runs: 63, violation: { name: 'CommittedEntryLost' } },
      spec
    ).ok,
    true
  );

  const nonMinimal = checkShrinkThresholds(
    { minimal: false, faults: ['1', '2'], runs: 2_000, violation: { name: 'CommittedEntryLost' } },
    spec
  );
  assert.equal(nonMinimal.ok, false);

  const tooManyFaults = checkShrinkThresholds(
    { minimal: true, faults: Array.from({ length: 21 }, (_, i) => String(i)), runs: 100, violation: { name: 'CommittedEntryLost' } },
    spec
  );
  assert.equal(tooManyFaults.ok, false);
});

test('runCampaign passes on healthy cluster and writes Markdown summary', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'campaign-test-ok-'));
  try {
    const bin = makeFakeCli(dir);
    const summaryFile = path.join(dir, 'summary.md');
    const opts = parseCampaignArgs([
      '--bin', bin,
      '--seeds', '5',
      '--workers', '2',
      '--vacuity-seeds', '2',
      '--summary-file', summaryFile,
    ]);
    const { report } = await runCampaign(opts);
    assert.equal(report.ok, true);
    assert.equal(report.safety.length, 4);
    assert.equal(report.vacuity.ok, true);
    assert.equal(report.plantedBugs.length, 3);
    assert.ok(fs.readFileSync(summaryFile, 'utf8').includes('## Safety campaign summary'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('runCampaign fails when a bug mode is forced on and saves failure artifacts', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'campaign-test-bug-'));
  try {
    const bin = makeFakeCli(dir);
    const failDir = path.join(dir, 'failures');
    const opts = parseCampaignArgs([
      '--bin', bin,
      '--seeds', '5',
      '--configs', '3:default',
      '--bug-override', 'ack-before-fsync',
      '--skip-planted-bugs',
      '--skip-vacuity',
      '--failure-dir', failDir,
    ]);
    const { report } = await runCampaign(opts);
    assert.equal(report.ok, false);
    assert.equal(report.safety[0].ok, false);
    assert.ok(fs.existsSync(path.join(failDir, 'safety-3n-default.json')));
    assert.ok(fs.existsSync(path.join(failDir, 'safety-3n-default-seed-6.log')));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('runCampaign fails vacuity check on an all-zero (calm) profile', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'campaign-test-calm-'));
  try {
    const bin = makeFakeCli(dir);
    const opts = parseCampaignArgs([
      '--bin', bin,
      '--seeds', '5',
      '--configs', '3:calm',
      '--vacuity-seeds', '2',
      '--skip-planted-bugs',
    ]);
    const { report, markdown } = await runCampaign(opts);
    assert.equal(report.ok, false);
    assert.equal(report.vacuity.ok, false);
    assert.ok(report.vacuity.missing.includes('leaderChangeAfterCrash'));
    assert.ok(report.vacuity.missing.includes('truncations'));
    assert.ok(formatSummaryMarkdown(report).includes('FAIL'));
    assert.ok(markdown.includes('vacuity check failed'));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test('analyzeVeinVacuityLog detects stateful recovery after crash and stateless mode', () => {
  const both = makeEventLog([
    { time_us: 100, kind: 13, node: 0, tag: 8, aux: 1 },
    { time_us: 200, kind: 3, node: 0, tag: 0, aux: 1 },
    { time_us: 300, kind: 13, node: 0, tag: 8, aux: 2 },
    { time_us: 400, kind: 13, node: 0, tag: 9, aux: 3 },
  ]);
  assert.deepEqual(analyzeVeinVacuityLog(both), { statefulAfterCrash: true, endedStateless: true });

  const noCrash = makeEventLog([
    { time_us: 100, kind: 13, node: 0, tag: 8, aux: 1 },
    { time_us: 200, kind: 13, node: 0, tag: 8, aux: 2 },
  ]);
  assert.deepEqual(analyzeVeinVacuityLog(noCrash), { statefulAfterCrash: false, endedStateless: false });
  assert.equal(checkVeinVacuityTotals({ statefulRuns: 50, statelessRuns: 100 }, 100).ok, false);
  assert.equal(checkVeinVacuityTotals({ statefulRuns: 100, statelessRuns: 100 }, 100).ok, true);
});

test('runCampaign Vein passes on healthy run and fails when issue-before-sync is forced on', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'campaign-test-vein-'));
  try {
    const bin = makeFakeCli(dir);
    const okOpts = parseCampaignArgs([
      '--protocol', 'vein',
      '--bin', bin,
      '--seeds', '5',
      '--workers', '2',
      '--vacuity-seeds', '3',
      '--vein-min-recoveries', '2',
    ]);
    const okRes = await runCampaign(okOpts);
    assert.equal(okRes.report.ok, true);
    assert.equal(okRes.report.vacuity.ok, true);
    assert.equal(okRes.report.plantedBugs.length, 1);

    const failDir = path.join(dir, 'vein-fail');
    const bugOpts = parseCampaignArgs([
      '--protocol', 'vein',
      '--bin', bin,
      '--seeds', '5',
      '--workers', '2',
      '--bug-override', 'issue-before-sync',
      '--skip-vacuity',
      '--skip-planted-bugs',
      '--failure-dir', failDir,
    ]);
    const bugRes = await runCampaign(bugOpts);
    assert.equal(bugRes.report.ok, false);
    assert.ok(fs.existsSync(path.join(failDir, 'safety-1n-vein.json')));
    assert.ok(fs.existsSync(path.join(failDir, 'safety-1n-vein-seed-6.log')));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
