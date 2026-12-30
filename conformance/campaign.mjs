#!/usr/bin/env node
// Raft safety campaign, RFC-0009 vacuity checks, and planted-bug shrink runner.
// Used by the `safety` PR CI job (10,000 seeds/config) and `nightly` workflow
// (100,000 seeds/config). Zero external dependencies; Node.js 24 built-ins only.

import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const execFileAsync = promisify(execFile);

const LOG_HEADER_SIZE = 96;
const LOG_RECORD_SIZE = 32;

export const DEFAULT_CONFIGS = Object.freeze([
  { nodes: 3, profile: 'default' },
  { nodes: 3, profile: 'storm' },
  { nodes: 5, profile: 'default' },
  { nodes: 5, profile: 'storm' },
]);

// RFC-0010#testing-strategy Vein campaign rates: crash 50%, lose 50%, tear 30%, rollback 20%.
export const VEIN_CAMPAIGN_ARGS = Object.freeze([
  '--protocol', 'vein',
  '--nodes', '1',
  '--profile', 'storm',
  '--set', 'crash_ppm=500000',
  '--set', 'disk_lose_ppm=500000',
  '--set', 'disk_tear_ppm=300000',
  '--set', 'rollback_ppm=200000',
]);

export const VEIN_PLANTED_BUG_CHECK = Object.freeze({
  name: 'issue-before-sync',
  protocol: 'vein',
  detectProfile: 'default',
  detectMaxSeeds: 1_000,
  shrinkProfile: 'default',
  shrinkSeed: '6',
  shrinkExtraArgs: ['--nodes', '1', '--set', 'max_events=5000'],
  expectedViolation: 'IndexReused',
  maxFaults: 3,
  maxRuns: 2_000,
});

// RFC-0008 OQ-2 settled thresholds (max_runs = 2,000, minimal = true).
export const PLANTED_BUG_CHECKS = Object.freeze([
  {
    name: 'ack-before-fsync',
    detectProfile: 'default',
    detectMaxSeeds: 10_000,
    shrinkProfile: 'default',
    shrinkSeed: '6',
    shrinkExtraArgs: [],
    expectedViolation: 'CommittedEntryLost',
    maxFaults: 20,
    maxRuns: 2_000,
  },
  {
    name: 'vote-amnesia',
    detectProfile: 'default',
    detectMaxSeeds: 10_000,
    shrinkProfile: 'default',
    shrinkSeed: '37393',
    shrinkExtraArgs: [],
    expectedViolation: 'TwoLeaders',
    maxFaults: 64,
    maxRuns: 2_000,
  },
  {
    name: 'vote-amnesia-storm',
    bugName: 'vote-amnesia',
    detectProfile: null,
    detectMaxSeeds: 0,
    shrinkProfile: 'storm',
    shrinkSeed: '274',
    shrinkExtraArgs: ['--set', 'max_events=5000'],
    expectedViolation: 'TwoLeaders',
    maxFaults: 64,
    maxRuns: 2_000,
  },
]);

export function parseConfigsArg(raw) {
  const parts = raw
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean);
  if (parts.length === 0) {
    throw new Error('--configs must list at least one nodes:profile pair');
  }
  return parts.map((item) => {
    const [nodesStr, profile] = item.split(':');
    const nodes = Number(nodesStr);
    if (!Number.isInteger(nodes) || (nodes !== 3 && nodes !== 5)) {
      throw new Error(`invalid Raft node count in --configs: ${item}`);
    }
    if (!['calm', 'default', 'storm'].includes(profile)) {
      throw new Error(`invalid profile in --configs: ${item}`);
    }
    return { nodes, profile };
  });
}

export function parseCampaignArgs(argv) {
  const opts = {
    protocol: 'raft',
    bin: '',
    seeds: 10_000,
    workers: 4,
    vacuitySeeds: 20,
    veinMinRecoveries: null,
    configs: DEFAULT_CONFIGS.map((c) => ({ ...c })),
    bugOverride: '',
    skipPlantedBugs: false,
    skipVacuity: false,
    failureDir: '',
    summaryFile: process.env.GITHUB_STEP_SUMMARY || '',
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`missing value for ${arg}`);
      return argv[++i];
    };
    if (arg === '--protocol') {
      opts.protocol = next();
      if (!['raft', 'vein'].includes(opts.protocol)) {
        throw new Error(`--protocol must be raft or vein, got ${opts.protocol}`);
      }
    } else if (arg === '--bin') {
      opts.bin = next();
    } else if (arg === '--seeds') {
      opts.seeds = Number(next());
      if (!Number.isInteger(opts.seeds) || opts.seeds < 1) {
        throw new Error(`--seeds must be a positive integer, got ${opts.seeds}`);
      }
    } else if (arg === '--workers') {
      opts.workers = Number(next());
      if (!Number.isInteger(opts.workers) || opts.workers < 1) {
        throw new Error(`--workers must be a positive integer, got ${opts.workers}`);
      }
    } else if (arg === '--vacuity-seeds') {
      opts.vacuitySeeds = Number(next());
      if (!Number.isInteger(opts.vacuitySeeds) || opts.vacuitySeeds < 1) {
        throw new Error(`--vacuity-seeds must be a positive integer, got ${opts.vacuitySeeds}`);
      }
    } else if (arg === '--vein-min-recoveries') {
      opts.veinMinRecoveries = Number(next());
      if (!Number.isInteger(opts.veinMinRecoveries) || opts.veinMinRecoveries < 1) {
        throw new Error(`--vein-min-recoveries must be a positive integer, got ${opts.veinMinRecoveries}`);
      }
    } else if (arg === '--configs') {
      opts.configs = parseConfigsArg(next());
    } else if (arg === '--bug-override') {
      opts.bugOverride = next();
    } else if (arg === '--skip-planted-bugs') {
      opts.skipPlantedBugs = true;
    } else if (arg === '--skip-vacuity') {
      opts.skipVacuity = true;
    } else if (arg === '--failure-dir') {
      opts.failureDir = next();
    } else if (arg === '--summary-file') {
      opts.summaryFile = next();
    } else if (arg === '--help' || arg === '-h') {
      opts.help = true;
    } else {
      throw new Error(`unknown argument: ${arg}`);
    }
  }

  if (!opts.help && !opts.bin) {
    throw new Error('--bin PATH is required');
  }
  return opts;
}

/**
 * Extract the first JSON object line from CLI stdout (ignoring any progress lines).
 */
export function parseJsonLine(text) {
  const lines = String(text || '').split(/\r?\n/);
  for (const line of lines) {
    const trimmed = line.trim();
    if (trimmed.startsWith('{') && trimmed.endsWith('}')) {
      return JSON.parse(trimmed);
    }
  }
  throw new Error(`no JSON object found in output: ${String(text || '').slice(0, 300)}`);
}

/**
 * Inspect a binary RFC-0006 event log for the four RFC-0009 vacuity situations:
 *   1. leaderChangeAfterCrash: LeaderElected in term T2 > T1 after leader of T1 crashed
 *   2. truncations: Observe(LogTruncated, tag=4)
 *   3. readsServed: Observe(ReadServed, tag=7)
 *   4. withheldVotes: Deliver(RequestVote, length=17) completing without VoteReply(length=6) or Crash
 */
export function analyzeVacuityLog(buf) {
  if (!Buffer.isBuffer(buf) || buf.length < LOG_HEADER_SIZE) {
    throw new Error(`invalid event log length: ${buf ? buf.length : 0}`);
  }
  const bodyBytes = buf.length - LOG_HEADER_SIZE;
  if (bodyBytes % LOG_RECORD_SIZE !== 0) {
    throw new Error(`event log body is not a multiple of ${LOG_RECORD_SIZE} bytes`);
  }

  const count = bodyBytes / LOG_RECORD_SIZE;
  const recs = new Array(count);
  for (let i = 0; i < count; i++) {
    const off = LOG_HEADER_SIZE + i * LOG_RECORD_SIZE;
    recs[i] = {
      time_us: buf.readBigUInt64LE(off),
      kind: buf.readUInt8(off + 8),
      node: buf.readUInt8(off + 9),
      peer: buf.readUInt8(off + 10),
      tag: buf.readUInt8(off + 11),
      aux: buf.readUInt32LE(off + 12),
    };
  }

  let leader = -1;
  let leaderTerm = 0;
  let leaderCrashed = false;
  let leaderChangeAfterCrash = 0;
  let truncations = 0;
  let readsServed = 0;
  let withheldVotes = 0;

  for (let i = 0; i < count; i++) {
    const r = recs[i];
    if (r.kind === 13 && r.tag === 1) {
      if (leaderCrashed && r.aux > leaderTerm) {
        leaderChangeAfterCrash++;
        leaderCrashed = false;
      }
      leader = r.node;
      leaderTerm = r.aux;
    } else if (r.kind === 3 && r.node === leader) {
      leaderCrashed = true;
    } else if (r.kind === 13 && r.tag === 4) {
      truncations++;
    } else if (r.kind === 13 && r.tag === 7) {
      readsServed++;
    } else if (r.kind === 6 && r.aux === 17) {
      let repliedOrCrashed = false;
      for (let j = i + 1; j < count; j++) {
        const next = recs[j];
        if (next.time_us !== r.time_us) break;
        if (
          next.kind === 1 ||
          next.kind === 2 ||
          next.kind === 6 ||
          next.kind === 7 ||
          next.kind === 8 ||
          next.kind === 9 ||
          next.kind === 16
        ) {
          break;
        }
        if (next.kind === 4 && next.node === r.node && next.peer === r.peer && next.aux === 6) {
          repliedOrCrashed = true;
          break;
        }
        if (next.kind === 3 && next.node === r.node) {
          repliedOrCrashed = true;
          break;
        }
      }
      if (!repliedOrCrashed) {
        withheldVotes++;
      }
    }
  }

  return { leaderChangeAfterCrash, truncations, readsServed, withheldVotes };
}

export function checkVacuityTotals(totals) {
  const missing = [];
  if (totals.leaderChangeAfterCrash < 1) missing.push('leaderChangeAfterCrash');
  if (totals.truncations < 1) missing.push('truncations');
  if (totals.readsServed < 1) missing.push('readsServed');
  if (totals.withheldVotes < 1) missing.push('withheldVotes');
  return { ok: missing.length === 0, missing };
}

/**
 * Inspect a Vein binary RFC-0006 event log for stateful recovery after crash
 * (`Crash` followed by `Observe(IndexIssued, tag=8)`) and stateless mode
 * (`Observe(StatelessSigned, tag=9)`).
 */
export function analyzeVeinVacuityLog(buf) {
  if (!Buffer.isBuffer(buf) || buf.length < LOG_HEADER_SIZE) {
    throw new Error(`invalid event log length: ${buf ? buf.length : 0}`);
  }
  const bodyBytes = buf.length - LOG_HEADER_SIZE;
  if (bodyBytes % LOG_RECORD_SIZE !== 0) {
    throw new Error(`event log body is not a multiple of ${LOG_RECORD_SIZE} bytes`);
  }
  const count = bodyBytes / LOG_RECORD_SIZE;
  let sawCrash = false;
  let statefulAfterCrash = false;
  let endedStateless = false;
  for (let i = 0; i < count; i++) {
    const off = LOG_HEADER_SIZE + i * LOG_RECORD_SIZE;
    const kind = buf.readUInt8(off + 8);
    const tag = buf.readUInt8(off + 11);
    if (kind === 3) {
      sawCrash = true;
    } else if (kind === 13 && tag === 8 && sawCrash) {
      statefulAfterCrash = true;
    } else if (kind === 13 && tag === 9) {
      endedStateless = true;
    }
  }
  return { statefulAfterCrash, endedStateless };
}

export function checkVeinVacuityTotals(totals, minRequired) {
  const missing = [];
  if (totals.statefulRuns < minRequired) {
    missing.push(`statefulRuns(${totals.statefulRuns} < ${minRequired})`);
  }
  if (totals.statelessRuns < minRequired) {
    missing.push(`statelessRuns(${totals.statelessRuns} < ${minRequired})`);
  }
  return { ok: missing.length === 0, missing };
}

export function checkShrinkThresholds(plan, spec) {
  const errors = [];
  if (!plan || typeof plan !== 'object') {
    return { ok: false, errors: ['missing shrink plan'] };
  }
  if (!plan.minimal) {
    errors.push(`minimal=${plan.minimal} (expected true)`);
  }
  const faultCount = Array.isArray(plan.faults) ? plan.faults.length : -1;
  if (faultCount < 1 || faultCount > spec.maxFaults) {
    errors.push(`faults=${faultCount} (expected 1..${spec.maxFaults})`);
  }
  if (typeof plan.runs !== 'number' || plan.runs < 1 || plan.runs > spec.maxRuns) {
    errors.push(`runs=${plan.runs} (expected 1..${spec.maxRuns})`);
  }
  if (spec.expectedViolation && plan.violation?.name !== spec.expectedViolation) {
    errors.push(`violation=${plan.violation?.name} (expected ${spec.expectedViolation})`);
  }
  return { ok: errors.length === 0, errors };
}

async function execCli(bin, args) {
  const t0 = Date.now();
  try {
    const { stdout, stderr } = await execFileAsync(bin, args, {
      maxBuffer: 64 * 1024 * 1024,
    });
    return { code: 0, stdout, stderr, elapsed_ms: Date.now() - t0 };
  } catch (err) {
    return {
      code: typeof err.code === 'number' ? err.code : 1,
      stdout: err.stdout || '',
      stderr: err.stderr || err.message || '',
      elapsed_ms: Date.now() - t0,
    };
  }
}

function ensureDir(dir) {
  if (dir) fs.mkdirSync(dir, { recursive: true });
}

export function formatSummaryMarkdown(report) {
  const lines = [];
  lines.push('## Safety campaign summary');
  lines.push('');
  lines.push('### Safety runs');
  lines.push('');
  lines.push('| Config | Seeds | Events | Failures | Elapsed | Status |');
  lines.push('|---|---:|---:|---:|---:|---|');
  for (const r of report.safety) {
    lines.push(
      `| ${r.nodes}-node ${r.profile} | ${r.seeds} | ${r.events} | ${r.failures} | ${(r.elapsed_ms / 1000).toFixed(1)} s | ${r.ok ? 'PASS' : 'FAIL'} |`
    );
  }
  lines.push('');

  if (report.vacuity) {
    const v = report.vacuity;
    if (v.protocol === 'vein') {
      lines.push(`### RFC-0010 Vein recovery vacuity checks (${v.seeds} seeds)`);
      lines.push('');
      lines.push('| Situation | Observed runs | Required | Status |');
      lines.push('|---|---:|---:|---|');
      lines.push(`| Recovered in stateful mode | ${v.totals.statefulRuns} | >= ${v.minRequired} | ${v.totals.statefulRuns >= v.minRequired ? 'PASS' : 'FAIL'} |`);
      lines.push(`| Ended in stateless mode | ${v.totals.statelessRuns} | >= ${v.minRequired} | ${v.totals.statelessRuns >= v.minRequired ? 'PASS' : 'FAIL'} |`);
      lines.push('');
    } else {
      lines.push(`### RFC-0009 vacuity checks (${v.seeds} seeds on ${v.nodes}-node ${v.profile})`);
      lines.push('');
      lines.push('| Situation | Observed | Required | Status |');
      lines.push('|---|---:|---:|---|');
      lines.push(`| Leader change after crash | ${v.totals.leaderChangeAfterCrash} | >= 1 | ${v.totals.leaderChangeAfterCrash >= 1 ? 'PASS' : 'FAIL'} |`);
      lines.push(`| Log truncation | ${v.totals.truncations} | >= 1 | ${v.totals.truncations >= 1 ? 'PASS' : 'FAIL'} |`);
      lines.push(`| Served local read | ${v.totals.readsServed} | >= 1 | ${v.totals.readsServed >= 1 ? 'PASS' : 'FAIL'} |`);
      lines.push(`| Withheld vote | ${v.totals.withheldVotes} | >= 1 | ${v.totals.withheldVotes >= 1 ? 'PASS' : 'FAIL'} |`);
      lines.push('');
    }
  }

  if (report.plantedBugs.length > 0) {
    lines.push('### Planted bug detection and shrinking');
    lines.push('');
    lines.push('| Check | Detected seed | Shrunk faults | Runs | Minimal | Plan replay | Status |');
    lines.push('|---|---|---|---|---|---|---|');
    for (const b of report.plantedBugs) {
      lines.push(
        `| ${b.name} | ${b.detectedSeed || 'n/a'} | ${b.faults ?? 'n/a'} / ${b.maxFaults} | ${b.runs ?? 'n/a'} / ${b.maxRuns} | ${b.minimal ?? 'n/a'} | ${b.replayOk ? 'PASS' : 'FAIL'} | ${b.ok ? 'PASS' : 'FAIL'} |`
      );
    }
    lines.push('');
  }

  if (report.errors.length > 0) {
    lines.push('### Failures');
    lines.push('');
    for (const err of report.errors) {
      lines.push(`- ${err}`);
    }
    lines.push('');
  }

  return lines.join('\n');
}

async function runVeinCampaign(opts) {
  const report = {
    ok: true,
    safety: [],
    vacuity: null,
    plantedBugs: [],
    errors: [],
  };
  const fail = (msg) => {
    report.ok = false;
    report.errors.push(msg);
  };

  // 1. Vein safety campaign at RFC-0010 rates (crash 50%, lose 50%, tear 30%, rollback 20%).
  const runArgs = [
    'run',
    ...VEIN_CAMPAIGN_ARGS,
    '--seeds', `1:${opts.seeds}`,
    '--workers', String(opts.workers),
    '--json',
  ];
  if (opts.bugOverride) {
    runArgs.push('--bug', opts.bugOverride);
  }
  const res = await execCli(opts.bin, runArgs);
  let parsed = null;
  try {
    parsed = parseJsonLine(res.stdout);
  } catch (e) {
    fail(`safety 1-node vein: exit=${res.code}, unparseable output: ${e.message}`);
    report.safety.push({
      nodes: 1,
      profile: 'vein-rfc0010',
      seeds: opts.seeds,
      events: '0',
      failures: 1,
      elapsed_ms: res.elapsed_ms,
      ok: false,
    });
  }
  if (parsed) {
    const failures = Array.isArray(parsed.failures) ? parsed.failures : [];
    const ok = res.code === 0 && failures.length === 0;
    report.safety.push({
      nodes: 1,
      profile: 'vein-rfc0010',
      seeds: opts.seeds,
      events: String(parsed.events || '0'),
      failures: failures.length,
      elapsed_ms: res.elapsed_ms,
      ok,
    });
    if (!ok) {
      const first = failures[0];
      const detail = first
        ? `seed=${first.seed} kind=${first.name} event_index=${first.event_index} trace_hash=${first.trace_hash}`
        : `exit=${res.code}`;
      fail(`safety 1-node vein failed (${detail})`);
      if (opts.failureDir) {
        ensureDir(opts.failureDir);
        fs.writeFileSync(path.join(opts.failureDir, 'safety-1n-vein.json'), JSON.stringify(parsed, null, 2));
        if (first) {
          const replayArgs = [
            'replay',
            ...VEIN_CAMPAIGN_ARGS,
            '--seed', String(first.seed),
            '--log', path.join(opts.failureDir, `safety-1n-vein-seed-${first.seed}.log`),
          ];
          if (opts.bugOverride) replayArgs.push('--bug', opts.bugOverride);
          await execCli(opts.bin, replayArgs);
        }
      }
    }
  }

  // 2. Vein recovery vacuity checks (stateful recovery after crash + stateless mode).
  if (!opts.skipVacuity) {
    const minReq = opts.veinMinRecoveries ?? (opts.seeds >= 50_000 ? 1_000 : 100);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-vein-vac-'));
    const totals = { statefulRuns: 0, statelessRuns: 0 };
    let nextSeed = 1;
    let replayErr = null;
    try {
      const workerCount = Math.min(opts.workers, opts.vacuitySeeds);
      await Promise.all(
        Array.from({ length: workerCount }, async () => {
          while (!replayErr) {
            const s = nextSeed++;
            if (s > opts.vacuitySeeds) break;
            const logPath = path.join(tmpDir, `seed-${s}.log`);
            const replayArgs = [
              'replay',
              ...VEIN_CAMPAIGN_ARGS,
              '--set', 'max_events=2000',
              '--seed', String(s),
              '--log', logPath,
            ];
            if (opts.bugOverride) replayArgs.push('--bug', opts.bugOverride);
            const r = await execCli(opts.bin, replayArgs);
            if (r.code !== 0 && r.code !== 10) {
              replayErr = `vein vacuity replay failed on seed ${s}: exit=${r.code}`;
              return;
            }
            const c = analyzeVeinVacuityLog(fs.readFileSync(logPath));
            if (c.statefulAfterCrash) totals.statefulRuns++;
            if (c.endedStateless) totals.statelessRuns++;
            fs.unlinkSync(logPath);
          }
        })
      );
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
    if (replayErr) fail(replayErr);
    const verdict = checkVeinVacuityTotals(totals, minReq);
    report.vacuity = {
      protocol: 'vein',
      nodes: 1,
      profile: 'vein-rfc0010',
      seeds: opts.vacuitySeeds,
      minRequired: minReq,
      totals,
      ok: verdict.ok,
      missing: verdict.missing,
    };
    if (!verdict.ok) {
      fail(`vein vacuity check failed: ${verdict.missing.join(', ')}`);
    }
  }

  // 3. Planted Vein bug (`issue-before-sync`) detection + shrink <= 3 faults + replay --plan.
  if (!opts.skipPlantedBugs) {
    const spec = VEIN_PLANTED_BUG_CHECK;
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-vein-bug-'));
    const entry = {
      name: spec.name,
      detectedSeed: null,
      faults: null,
      maxFaults: spec.maxFaults,
      runs: null,
      maxRuns: spec.maxRuns,
      minimal: null,
      replayOk: false,
      ok: true,
    };
    try {
      const detRes = await execCli(opts.bin, [
        'run',
        '--protocol', 'vein',
        '--nodes', '1',
        '--profile', spec.detectProfile,
        '--bug', spec.name,
        '--seeds', `1:${spec.detectMaxSeeds}`,
        '--workers', String(opts.workers),
        '--json',
      ]);
      const detData = parseJsonLine(detRes.stdout);
      if (detRes.code !== 10 || !Array.isArray(detData.failures) || detData.failures.length === 0) {
        entry.ok = false;
        fail(`planted bug ${spec.name} was not detected within ${spec.detectMaxSeeds} seeds`);
      } else {
        entry.detectedSeed = String(detData.failures[0].seed);
      }

      const planPath = path.join(tmpDir, `${spec.name}.plan.json`);
      const shrinkRes = await execCli(opts.bin, [
        'shrink',
        '--protocol', 'vein',
        '--profile', spec.shrinkProfile,
        '--bug', spec.name,
        '--seed', spec.shrinkSeed,
        ...spec.shrinkExtraArgs,
        '--out', planPath,
        '--json',
      ]);
      const plan = parseJsonLine(shrinkRes.stdout);
      if (shrinkRes.code !== 10) {
        entry.ok = false;
        fail(`planted bug ${spec.name} shrink failed on seed ${spec.shrinkSeed}: exit=${shrinkRes.code}`);
      } else {
        entry.faults = Array.isArray(plan.faults) ? plan.faults.length : -1;
        entry.runs = plan.runs;
        entry.minimal = plan.minimal;
        const verdict = checkShrinkThresholds(plan, spec);
        if (!verdict.ok) {
          entry.ok = false;
          fail(`planted bug ${spec.name} threshold check failed: ${verdict.errors.join('; ')}`);
        }
        if (fs.existsSync(planPath)) {
          const repRes = await execCli(opts.bin, ['replay', '--plan', planPath, '--json']);
          if (repRes.code === 10) entry.replayOk = true;
          else {
            entry.ok = false;
            fail(`planted bug ${spec.name} plan replay failed: exit=${repRes.code}`);
          }
        }
      }
      if (!entry.ok && opts.failureDir && fs.existsSync(planPath)) {
        ensureDir(opts.failureDir);
        fs.copyFileSync(planPath, path.join(opts.failureDir, `${spec.name}.plan.json`));
      }
    } catch (e) {
      entry.ok = false;
      fail(`planted bug ${spec.name} error: ${e.message}`);
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
    report.plantedBugs.push(entry);
  }

  const md = formatSummaryMarkdown(report);
  if (opts.summaryFile) {
    fs.appendFileSync(opts.summaryFile, md + '\n');
  }
  return { report, markdown: md };
}

export async function runCampaign(opts) {
  if (opts.protocol === 'vein') {
    return runVeinCampaign(opts);
  }
  const report = {
    ok: true,
    safety: [],
    vacuity: null,
    plantedBugs: [],
    errors: [],
  };

  const fail = (msg) => {
    report.ok = false;
    report.errors.push(msg);
  };

  // 1. Raft safety runs across all configured (nodes, profile) pairs.
  for (const cfg of opts.configs) {
    const args = [
      'run',
      '--protocol', 'raft',
      '--nodes', String(cfg.nodes),
      '--profile', cfg.profile,
      '--seeds', `1:${opts.seeds}`,
      '--workers', String(opts.workers),
      '--json',
    ];
    if (opts.bugOverride) {
      args.push('--bug', opts.bugOverride);
    }

    const res = await execCli(opts.bin, args);
    let parsed = null;
    try {
      parsed = parseJsonLine(res.stdout);
    } catch (e) {
      fail(`safety ${cfg.nodes}-node ${cfg.profile}: exit=${res.code}, unparseable output: ${e.message}`);
      report.safety.push({
        nodes: cfg.nodes,
        profile: cfg.profile,
        seeds: opts.seeds,
        events: '0',
        failures: 1,
        elapsed_ms: res.elapsed_ms,
        ok: false,
      });
      continue;
    }

    const failures = Array.isArray(parsed.failures) ? parsed.failures : [];
    const ok = res.code === 0 && failures.length === 0;
    report.safety.push({
      nodes: cfg.nodes,
      profile: cfg.profile,
      seeds: opts.seeds,
      events: String(parsed.events || '0'),
      failures: failures.length,
      elapsed_ms: res.elapsed_ms,
      ok,
    });

    if (!ok) {
      const first = failures[0];
      const detail = first
        ? `seed=${first.seed} kind=${first.name} event_index=${first.event_index} trace_hash=${first.trace_hash}`
        : `exit=${res.code}`;
      fail(`safety ${cfg.nodes}-node ${cfg.profile} failed (${detail})`);

      if (opts.failureDir) {
        ensureDir(opts.failureDir);
        const tag = `safety-${cfg.nodes}n-${cfg.profile}`;
        fs.writeFileSync(path.join(opts.failureDir, `${tag}.json`), JSON.stringify(parsed, null, 2));
        if (first) {
          const replayArgs = [
            'replay',
            '--protocol', 'raft',
            '--nodes', String(cfg.nodes),
            '--profile', cfg.profile,
            '--seed', String(first.seed),
            '--log', path.join(opts.failureDir, `${tag}-seed-${first.seed}.log`),
          ];
          if (opts.bugOverride) replayArgs.push('--bug', opts.bugOverride);
          await execCli(opts.bin, replayArgs);
        }
      }
    }
  }

  // 2. RFC-0009 vacuity checks over a sample of seeds.
  if (!opts.skipVacuity) {
    const vacCfg = opts.configs.find((c) => c.profile === 'default') || opts.configs[0];
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-vacuity-'));
    const totals = { leaderChangeAfterCrash: 0, truncations: 0, readsServed: 0, withheldVotes: 0 };
    try {
      for (let s = 1; s <= opts.vacuitySeeds; s++) {
        const logPath = path.join(tmpDir, `seed-${s}.log`);
        const replayArgs = [
          'replay',
          '--protocol', 'raft',
          '--nodes', String(vacCfg.nodes),
          '--profile', vacCfg.profile,
          '--seed', String(s),
          '--log', logPath,
        ];
        if (opts.bugOverride) replayArgs.push('--bug', opts.bugOverride);
        const res = await execCli(opts.bin, replayArgs);
        if (res.code !== 0 && res.code !== 10) {
          fail(`vacuity replay failed on ${vacCfg.nodes}-node ${vacCfg.profile} seed ${s}: exit=${res.code}`);
          break;
        }
        const counts = analyzeVacuityLog(fs.readFileSync(logPath));
        totals.leaderChangeAfterCrash += counts.leaderChangeAfterCrash;
        totals.truncations += counts.truncations;
        totals.readsServed += counts.readsServed;
        totals.withheldVotes += counts.withheldVotes;
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }

    const verdict = checkVacuityTotals(totals);
    report.vacuity = {
      nodes: vacCfg.nodes,
      profile: vacCfg.profile,
      seeds: opts.vacuitySeeds,
      totals,
      ok: verdict.ok,
      missing: verdict.missing,
    };
    if (!verdict.ok) {
      fail(`vacuity check failed on ${vacCfg.nodes}-node ${vacCfg.profile}: missing ${verdict.missing.join(', ')}`);
    }
  }

  // 3. Planted Raft bugs: detect within 10,000 seeds and shrink within OQ-2 thresholds.
  if (!opts.skipPlantedBugs) {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-planted-'));
    try {
      for (const spec of PLANTED_BUG_CHECKS) {
        const bugArg = spec.bugName || spec.name;
        const entry = {
          name: spec.name,
          detectedSeed: null,
          faults: null,
          maxFaults: spec.maxFaults,
          runs: null,
          maxRuns: spec.maxRuns,
          minimal: null,
          replayOk: false,
          ok: true,
        };

        // 3a. Detection check (for default profile planted bugs).
        if (spec.detectProfile) {
          const detRes = await execCli(opts.bin, [
            'run',
            '--protocol', 'raft',
            '--profile', spec.detectProfile,
            '--bug', bugArg,
            '--seeds', `1:${spec.detectMaxSeeds}`,
            '--workers', String(opts.workers),
            '--json',
          ]);
          let detData = null;
          try {
            detData = parseJsonLine(detRes.stdout);
          } catch (e) {
            entry.ok = false;
            fail(`planted bug ${spec.name} detection parse error: ${e.message}`);
          }
          if (detRes.code !== 10 || !detData || !Array.isArray(detData.failures) || detData.failures.length === 0) {
            entry.ok = false;
            fail(`planted bug ${spec.name} was not detected within ${spec.detectMaxSeeds} seeds on ${spec.detectProfile}`);
          } else {
            entry.detectedSeed = String(detData.failures[0].seed);
          }
        }

        // 3b. Shrink golden seed and verify OQ-2 thresholds + deterministic plan replay.
        const planPath = path.join(tmpDir, `${spec.name}.plan.json`);
        const shrinkArgs = [
          'shrink',
          '--protocol', 'raft',
          '--profile', spec.shrinkProfile,
          '--bug', bugArg,
          '--seed', spec.shrinkSeed,
          ...spec.shrinkExtraArgs,
          '--out', planPath,
          '--json',
        ];
        const shrinkRes = await execCli(opts.bin, shrinkArgs);
        let plan = null;
        try {
          plan = parseJsonLine(shrinkRes.stdout);
        } catch (e) {
          entry.ok = false;
          fail(`planted bug ${spec.name} shrink parse error: ${e.message}`);
        }
        if (shrinkRes.code !== 10 || !plan) {
          entry.ok = false;
          fail(`planted bug ${spec.name} shrink failed on seed ${spec.shrinkSeed}: exit=${shrinkRes.code}`);
        } else {
          entry.faults = Array.isArray(plan.faults) ? plan.faults.length : -1;
          entry.runs = plan.runs;
          entry.minimal = plan.minimal;
          const verdict = checkShrinkThresholds(plan, spec);
          if (!verdict.ok) {
            entry.ok = false;
            fail(`planted bug ${spec.name} threshold check failed: ${verdict.errors.join('; ')}`);
          }

          // 3c. Verify deterministic plan replay reproduces the exact trace hash.
          if (fs.existsSync(planPath)) {
            const repRes = await execCli(opts.bin, ['replay', '--plan', planPath, '--json']);
            if (repRes.code === 10) {
              entry.replayOk = true;
            } else {
              entry.ok = false;
              fail(`planted bug ${spec.name} plan replay failed: exit=${repRes.code}`);
            }
          } else {
            entry.ok = false;
            fail(`planted bug ${spec.name} did not write plan file`);
          }
        }

        if (!entry.ok && opts.failureDir && fs.existsSync(planPath)) {
          ensureDir(opts.failureDir);
          fs.copyFileSync(planPath, path.join(opts.failureDir, `${spec.name}.plan.json`));
        }

        report.plantedBugs.push(entry);
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }

  const md = formatSummaryMarkdown(report);
  if (opts.summaryFile) {
    fs.appendFileSync(opts.summaryFile, md + '\n');
  }

  return { report, markdown: md };
}

async function main() {
  const opts = parseCampaignArgs(process.argv.slice(2));
  if (opts.help) {
    console.log(
      'Usage: node conformance/campaign.mjs --bin PATH [--seeds N] [--workers N] [--vacuity-seeds N] [--configs LIST] [--bug-override NAME] [--failure-dir DIR] [--summary-file PATH]'
    );
    return;
  }

  const { report, markdown } = await runCampaign(opts);
  console.log(markdown);
  if (!report.ok) {
    process.exit(1);
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((err) => {
    console.error(`campaign error: ${err.message}`);
    process.exit(1);
  });
}
