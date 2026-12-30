#!/usr/bin/env node
// Shared seed set and golden table generator/verifier (RFC-0012#seed-sets).
// Regenerates golden.tsv via `bloodline-spec batch` (Lean emitter only),
// checks the 256-run mix and violation invariants, and compares against
// `conformance/golden.tsv`.
// Zero external dependencies; Node.js 24 built-ins only.

import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const execFileAsync = promisify(execFile);

export const SHARED_SET_COUNT = 256;
export const SHARED_MAX_EVENTS = 5000;
export const MIN_VIOLATIONS_PER_BUG = 8;

export const SEEDS_HEADER = 'profile\tprotocol\tnodes\tbug\tseed';
export const GOLDEN_HEADER =
  'profile\tprotocol\tnodes\tbug\tseed\ttrace_hash\trecords\tend_reason\tviolation_kind';

export const PROTOCOL_CODES = Object.freeze({
  raft: 1,
  vein: 2,
  echo: 3,
});

export const BUG_CODES = Object.freeze({
  echo: Object.freeze({ none: 0 }),
  raft: Object.freeze({ none: 0, VoteAmnesia: 1, AckBeforeFsync: 2 }),
  vein: Object.freeze({ none: 0, IssueBeforeSync: 1 }),
});

// Expected non-malformed violation kinds per bug mode (RFC-0007#built-in-checks).
export const EXPECTED_VIOLATION_KINDS = Object.freeze({
  VoteAmnesia: new Set([1, 2, 3, 4, 5, 6]),
  AckBeforeFsync: new Set([3, 4, 5, 6]),
  IssueBeforeSync: new Set([7]),
});

const VALID_PROFILES = new Set(['calm', 'default', 'storm']);
const VALID_END_REASONS = new Set(['budget', 'quiescent', 'violation']);

const PROFILE_PARAMS = Object.freeze({
  calm: Object.freeze({
    dropPpm: 0,
    dupPpm: 0,
    reorderPpm: 0,
    reorderWindowUs: 20000,
    partitionPpm: 0,
    partitionAsymPpm: 0,
    crashPpm: 0,
    downtimeMaxUs: 300000,
    clockDriftPpm: 0,
    clockJumpPpm: 0,
    clockJumpMaxUs: 5000000,
    diskLosePpm: 0,
    diskTearPpm: 0,
    rollbackPpm: 0,
    clientIntervalUs: 20000,
  }),
  default: Object.freeze({
    dropPpm: 10000,
    dupPpm: 5000,
    reorderPpm: 20000,
    reorderWindowUs: 20000,
    partitionPpm: 100000,
    partitionAsymPpm: 300000,
    crashPpm: 50000,
    downtimeMaxUs: 300000,
    clockDriftPpm: 200,
    clockJumpPpm: 10000,
    clockJumpMaxUs: 5000000,
    diskLosePpm: 300000,
    diskTearPpm: 100000,
    rollbackPpm: 0,
    clientIntervalUs: 20000,
  }),
  storm: Object.freeze({
    dropPpm: 100000,
    dupPpm: 50000,
    reorderPpm: 200000,
    reorderWindowUs: 50000,
    partitionPpm: 300000,
    partitionAsymPpm: 300000,
    crashPpm: 200000,
    downtimeMaxUs: 300000,
    clockDriftPpm: 10000,
    clockJumpPpm: 100000,
    clockJumpMaxUs: 5000000,
    diskLosePpm: 500000,
    diskTearPpm: 300000,
    rollbackPpm: 0,
    clientIntervalUs: 20000,
  }),
});

/**
 * Encode a shared-set run key into its canonical 80-byte RFC-0006 config as
 * unpadded base64url (with max_events = 5,000 per RFC-0012#seed-sets).
 */
export function encodeSharedConfig({ profile, protocol, nodes, bug, maxEvents = SHARED_MAX_EVENTS }) {
  if (!VALID_PROFILES.has(profile)) {
    throw new Error(`unknown profile: '${profile}'`);
  }
  const protoCode = PROTOCOL_CODES[protocol];
  if (protoCode === undefined) {
    throw new Error(`unknown protocol: '${protocol}'`);
  }
  const bugMap = BUG_CODES[protocol];
  const bugCode = bugMap[bug];
  if (bugCode === undefined) {
    throw new Error(`unknown bug '${bug}' for protocol '${protocol}'`);
  }
  if (!Number.isInteger(nodes)) {
    throw new Error(`invalid nodes: '${nodes}'`);
  }
  if (protocol === 'raft') {
    if (nodes !== 3 && nodes !== 5) {
      throw new Error(`invalid raft node count: ${nodes} (expected 3 or 5)`);
    }
  } else if (nodes < 1 || nodes > 8) {
    throw new Error(`invalid ${protocol} node count: ${nodes} (expected 1..8)`);
  }

  const p = PROFILE_PARAMS[profile];
  const buf = Buffer.alloc(80);
  buf.writeUInt8(1, 0);
  buf.writeUInt8(protoCode, 1);
  buf.writeUInt8(bugCode, 2);
  buf.writeUInt8(nodes, 3);
  buf.writeUInt32LE(maxEvents, 4);
  buf.writeUInt32LE(500000, 8);
  buf.writeUInt32LE(1000, 12);
  buf.writeUInt32LE(10000, 16);
  buf.writeUInt32LE(p.dropPpm, 20);
  buf.writeUInt32LE(p.dupPpm, 24);
  buf.writeUInt32LE(p.reorderPpm, 28);
  buf.writeUInt32LE(p.reorderWindowUs, 32);
  buf.writeUInt32LE(p.partitionPpm, 36);
  buf.writeUInt32LE(p.partitionAsymPpm, 40);
  buf.writeUInt32LE(p.crashPpm, 44);
  buf.writeUInt32LE(p.downtimeMaxUs, 48);
  buf.writeUInt32LE(p.clockDriftPpm, 52);
  buf.writeUInt32LE(p.clockJumpPpm, 56);
  buf.writeUInt32LE(p.clockJumpMaxUs, 60);
  buf.writeUInt32LE(p.diskLosePpm, 64);
  buf.writeUInt32LE(p.diskTearPpm, 68);
  buf.writeUInt32LE(p.rollbackPpm, 72);
  buf.writeUInt32LE(p.clientIntervalUs, 76);
  return buf.toString('base64url');
}

function parseSeedDecimal(raw, lineNo) {
  if (!/^(0|[1-9][0-9]*)$/.test(raw)) {
    throw new Error(`line ${lineNo}: invalid u64 decimal seed '${raw}'`);
  }
  const n = BigInt(raw);
  if (n < 0n || n > 18446744073709551615n) {
    throw new Error(`line ${lineNo}: seed '${raw}' exceeds u64 range`);
  }
  return raw;
}

export function runKey(row) {
  return `${row.profile}\t${row.protocol}\t${row.nodes}\t${row.bug}\t${row.seed}`;
}

/**
 * Parse `conformance/seeds.tsv` into validated run entries.
 */
export function parseSeedsTsv(text) {
  const rawLines = text.split(/\r?\n/);
  const rows = [];
  const seen = new Set();
  let sawHeader = false;

  for (let i = 0; i < rawLines.length; i++) {
    const lineNo = i + 1;
    const line = rawLines[i].trim();
    if (!line || line.startsWith('#')) continue;

    if (!sawHeader) {
      if (line !== SEEDS_HEADER) {
        throw new Error(`line ${lineNo}: expected header '${SEEDS_HEADER}', got '${line}'`);
      }
      sawHeader = true;
      continue;
    }

    const cols = line.split('\t');
    if (cols.length !== 5) {
      throw new Error(`line ${lineNo}: expected 5 tab-separated columns, got ${cols.length}`);
    }
    const [profile, protocol, nodesStr, bug, seedStr] = cols;
    if (!/^[1-9][0-9]*$/.test(nodesStr)) {
      throw new Error(`line ${lineNo}: invalid nodes '${nodesStr}'`);
    }
    const nodes = Number(nodesStr);
    const seed = parseSeedDecimal(seedStr, lineNo);

    // Validate field combinations via canonical encoder.
    encodeSharedConfig({ profile, protocol, nodes, bug });

    const row = { profile, protocol, nodes, bug, seed };
    const key = runKey(row);
    if (seen.has(key)) {
      throw new Error(`line ${lineNo}: duplicate run key '${key}'`);
    }
    seen.add(key);
    rows.push(row);
  }

  if (!sawHeader) {
    throw new Error(`missing header '${SEEDS_HEADER}'`);
  }
  return rows;
}

/**
 * Parse `conformance/golden.tsv` into validated golden rows.
 */
export function parseGoldenTsv(text) {
  const rawLines = text.split(/\r?\n/);
  const rows = [];
  let sawHeader = false;

  for (let i = 0; i < rawLines.length; i++) {
    const lineNo = i + 1;
    const line = rawLines[i].trim();
    if (!line || line.startsWith('#')) continue;

    if (!sawHeader) {
      if (line !== GOLDEN_HEADER) {
        throw new Error(`line ${lineNo}: expected header '${GOLDEN_HEADER}', got '${line}'`);
      }
      sawHeader = true;
      continue;
    }

    const cols = line.split('\t');
    if (cols.length !== 9) {
      throw new Error(`line ${lineNo}: expected 9 tab-separated columns, got ${cols.length}`);
    }
    const [
      profile,
      protocol,
      nodesStr,
      bug,
      seedStr,
      traceHash,
      recordsStr,
      endReason,
      violationKindStr,
    ] = cols;

    if (!/^[1-9][0-9]*$/.test(nodesStr)) {
      throw new Error(`line ${lineNo}: invalid nodes '${nodesStr}'`);
    }
    const nodes = Number(nodesStr);
    const seed = parseSeedDecimal(seedStr, lineNo);
    encodeSharedConfig({ profile, protocol, nodes, bug });

    if (!/^[0-9a-f]{16}$/.test(traceHash)) {
      throw new Error(`line ${lineNo}: invalid trace_hash '${traceHash}'`);
    }
    if (!/^(0|[1-9][0-9]*)$/.test(recordsStr)) {
      throw new Error(`line ${lineNo}: invalid records '${recordsStr}'`);
    }
    if (!VALID_END_REASONS.has(endReason)) {
      throw new Error(`line ${lineNo}: invalid end_reason '${endReason}'`);
    }
    if (!/^(0|[1-9][0-9]*)$/.test(violationKindStr)) {
      throw new Error(`line ${lineNo}: invalid violation_kind '${violationKindStr}'`);
    }

    rows.push({
      profile,
      protocol,
      nodes,
      bug,
      seed,
      traceHash,
      records: Number(recordsStr),
      endReason,
      violationKind: Number(violationKindStr),
    });
  }

  if (!sawHeader) {
    throw new Error(`missing header '${GOLDEN_HEADER}'`);
  }
  return rows;
}

/**
 * Format golden rows into the canonical `conformance/golden.tsv` text.
 */
export function formatGoldenTsv(rows) {
  const lines = [GOLDEN_HEADER];
  for (const r of rows) {
    lines.push(
      [
        r.profile,
        r.protocol,
        r.nodes,
        r.bug,
        r.seed,
        r.traceHash,
        r.records,
        r.endReason,
        r.violationKind,
      ].join('\t'),
    );
  }
  return `${lines.join('\n')}\n`;
}

/**
 * Validate the shared seed set mix required by RFC-0012#seed-sets.
 */
export function validateSeedMix(seeds) {
  const errors = [];

  if (seeds.length !== SHARED_SET_COUNT) {
    errors.push(`expected ${SHARED_SET_COUNT} runs in seeds.tsv, got ${seeds.length}`);
  }

  const profiles = new Set(seeds.map((s) => s.profile));
  for (const p of ['calm', 'default', 'storm']) {
    if (!profiles.has(p)) {
      errors.push(`missing profile '${p}' in seeds.tsv`);
    }
  }

  const requiredCombos = [
    ['echo', 1],
    ['echo', 3],
    ['echo', 8],
    ['raft', 3],
    ['raft', 5],
    ['vein', 1],
    ['vein', 3],
  ];
  const comboSet = new Set(seeds.map((s) => `${s.protocol}:${s.nodes}`));
  for (const [proto, nodes] of requiredCombos) {
    if (!comboSet.has(`${proto}:${nodes}`)) {
      errors.push(`missing required protocol/nodes combination '${proto}' with ${nodes} node(s)`);
    }
  }

  const bugCounts = { VoteAmnesia: 0, AckBeforeFsync: 0, IssueBeforeSync: 0 };
  for (const s of seeds) {
    if (Object.hasOwn(bugCounts, s.bug)) {
      bugCounts[s.bug] += 1;
    }
  }
  for (const [bug, count] of Object.entries(bugCounts)) {
    if (count < MIN_VIOLATIONS_PER_BUG) {
      errors.push(
        `bug mode '${bug}' has only ${count} run(s) in seeds.tsv (need at least ${MIN_VIOLATIONS_PER_BUG})`,
      );
    }
  }

  return { ok: errors.length === 0, errors };
}

/**
 * Validate golden results against RFC-0012#seed-sets and Issue #23 acceptance criteria:
 * - Every non-bug run ends without violation (violation_kind == 0).
 * - Every bug-mode run ends in a violation of an expected kind.
 * - At least 8 violating runs for each bug mode.
 */
export function validateGoldenResults(seeds, goldenRows) {
  const errors = [];

  if (seeds.length !== goldenRows.length) {
    errors.push(
      `row count mismatch: seeds.tsv has ${seeds.length} row(s), golden has ${goldenRows.length}`,
    );
    return { ok: false, errors, violationCounts: {} };
  }

  const violationCounts = {
    VoteAmnesia: 0,
    AckBeforeFsync: 0,
    IssueBeforeSync: 0,
  };

  for (let i = 0; i < seeds.length; i++) {
    const s = seeds[i];
    const g = goldenRows[i];
    const sk = runKey(s);
    const gk = runKey(g);
    if (sk !== gk) {
      errors.push(`row ${i + 1}: key mismatch (seeds='${sk}', golden='${gk}')`);
      continue;
    }

    if (g.bug === 'none') {
      if (g.endReason === 'violation' || g.violationKind !== 0) {
        errors.push(
          `row ${i + 1} (${gk}): non-bug run ended in violation (end_reason=${g.endReason}, violation_kind=${g.violationKind})`,
        );
      }
    } else {
      const expectedKinds = EXPECTED_VIOLATION_KINDS[g.bug];
      if (!expectedKinds) {
        errors.push(`row ${i + 1} (${gk}): unexpected bug mode '${g.bug}'`);
      } else if (g.endReason !== 'violation' || !expectedKinds.has(g.violationKind)) {
        errors.push(
          `row ${i + 1} (${gk}): bug run did not end in expected violation (end_reason=${g.endReason}, violation_kind=${g.violationKind})`,
        );
      } else {
        violationCounts[g.bug] += 1;
      }
    }
  }

  for (const [bug, count] of Object.entries(violationCounts)) {
    if (count < MIN_VIOLATIONS_PER_BUG) {
      errors.push(
        `bug mode '${bug}' has only ${count} violating run(s) (need at least ${MIN_VIOLATIONS_PER_BUG})`,
      );
    }
  }

  return { ok: errors.length === 0, errors, violationCounts };
}

/**
 * Run `bloodline-spec batch` over the given seeds and return golden rows in exact seed order.
 */
export async function generateGolden(seeds, { specBin, jobs = 1 }) {
  if (!Number.isInteger(jobs) || jobs < 1) {
    throw new Error(`invalid --jobs value: ${jobs}`);
  }
  const workerCount = Math.min(jobs, Math.max(1, seeds.length));
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'bloodline-golden-'));

  try {
    // Partition indices round-robin so expensive runs are balanced when jobs > 1.
    const buckets = Array.from({ length: workerCount }, () => []);
    for (let i = 0; i < seeds.length; i++) {
      buckets[i % workerCount].push(i);
    }

    const results = new Array(seeds.length);

    await Promise.all(
      buckets.map(async (indices, workerIdx) => {
        if (indices.length === 0) return;
        const listPath = path.join(tmpDir, `batch_${workerIdx}.tsv`);
        const outDir = path.join(tmpDir, `out_${workerIdx}`);
        const lines = indices.map((idx) => {
          const s = seeds[idx];
          const cfg = encodeSharedConfig(s);
          return `run_${idx}\t${s.seed}\t${cfg}`;
        });
        fs.writeFileSync(listPath, `${lines.join('\n')}\n`, 'utf8');

        const { stdout } = await execFileAsync(
          specBin,
          ['batch', '--list', listPath, '--out-dir', outDir],
          { maxBuffer: 16 * 1024 * 1024 },
        );

        const outLines = stdout
          .trim()
          .split(/\r?\n/)
          .filter((l) => l.length > 0);
        if (outLines.length !== indices.length) {
          throw new Error(
            `worker ${workerIdx}: expected ${indices.length} output lines, got ${outLines.length}`,
          );
        }

        for (let k = 0; k < outLines.length; k++) {
          const cols = outLines[k].split('\t');
          if (cols.length !== 5) {
            throw new Error(`worker ${workerIdx} line ${k + 1}: unexpected output '${outLines[k]}'`);
          }
          const [key, traceHash, recordsStr, endReason, violationKindStr] = cols;
          const idx = indices[k];
          if (key !== `run_${idx}`) {
            throw new Error(`worker ${workerIdx}: expected key 'run_${idx}', got '${key}'`);
          }
          const s = seeds[idx];
          results[idx] = {
            profile: s.profile,
            protocol: s.protocol,
            nodes: s.nodes,
            bug: s.bug,
            seed: s.seed,
            traceHash,
            records: Number(recordsStr),
            endReason,
            violationKind: Number(violationKindStr),
          };
        }
      }),
    );

    return results;
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function parseCliArgs(argv) {
  const opts = {
    update: false,
    jobs: 1,
    seedsPath: path.resolve(process.cwd(), 'conformance/seeds.tsv'),
    goldenPath: path.resolve(process.cwd(), 'conformance/golden.tsv'),
    specBin: path.resolve(process.cwd(), 'spec/.lake/build/bin/bloodline-spec'),
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--update') {
      opts.update = true;
    } else if (arg === '--jobs') {
      const val = argv[++i];
      if (!val || !/^[1-9][0-9]*$/.test(val)) {
        throw new Error(`invalid --jobs value: '${val ?? ''}'`);
      }
      opts.jobs = Number(val);
    } else if (arg === '--seeds') {
      opts.seedsPath = path.resolve(argv[++i] ?? '');
    } else if (arg === '--golden') {
      opts.goldenPath = path.resolve(argv[++i] ?? '');
    } else if (arg === '--spec-bin') {
      opts.specBin = path.resolve(argv[++i] ?? '');
    } else {
      throw new Error(`unknown argument: '${arg}'`);
    }
  }
  return opts;
}

async function main() {
  let opts;
  try {
    opts = parseCliArgs(process.argv.slice(2));
  } catch (err) {
    console.error(`error: ${err.message}`);
    process.exit(2);
  }

  if (!fs.existsSync(opts.specBin)) {
    console.error(`error: Lean emitter not found at '${opts.specBin}'; run 'cd spec && lake build' first`);
    process.exit(2);
  }

  const seedsText = fs.readFileSync(opts.seedsPath, 'utf8');
  const seeds = parseSeedsTsv(seedsText);
  const mix = validateSeedMix(seeds);
  if (!mix.ok) {
    for (const e of mix.errors) console.error(`seed mix error: ${e}`);
    process.exit(1);
  }

  const t0 = Date.now();
  const generated = await generateGolden(seeds, { specBin: opts.specBin, jobs: opts.jobs });
  const elapsedSec = ((Date.now() - t0) / 1000).toFixed(2);

  const check = validateGoldenResults(seeds, generated);
  if (!check.ok) {
    for (const e of check.errors) console.error(`golden invariant error: ${e}`);
    process.exit(1);
  }

  const generatedText = formatGoldenTsv(generated);

  if (opts.update) {
    fs.writeFileSync(opts.goldenPath, generatedText, 'utf8');
    console.log(
      `updated ${path.relative(process.cwd(), opts.goldenPath)} (${generated.length} runs in ${elapsedSec}s; violations: VoteAmnesia=${check.violationCounts.VoteAmnesia}, AckBeforeFsync=${check.violationCounts.AckBeforeFsync}, IssueBeforeSync=${check.violationCounts.IssueBeforeSync})`,
    );
    return;
  }

  if (!fs.existsSync(opts.goldenPath)) {
    console.error(`error: golden table not found at '${opts.goldenPath}'`);
    process.exit(1);
  }

  const existingText = fs.readFileSync(opts.goldenPath, 'utf8');
  // Parse existing golden to catch formatting/schema errors clearly too.
  parseGoldenTsv(existingText);

  if (existingText !== generatedText) {
    const expLines = existingText.split('\n');
    const gotLines = generatedText.split('\n');
    const maxLen = Math.max(expLines.length, gotLines.length);
    for (let i = 0; i < maxLen; i++) {
      if (expLines[i] !== gotLines[i]) {
        console.error(`golden mismatch at line ${i + 1}:`);
        console.error(`  checked-in: ${expLines[i] ?? '<EOF>'}`);
        console.error(`  generated:  ${gotLines[i] ?? '<EOF>'}`);
        break;
      }
    }
    process.exit(1);
  }

  console.log(
    `ok: golden table matches Lean emitter (${generated.length} runs in ${elapsedSec}s; violations: VoteAmnesia=${check.violationCounts.VoteAmnesia}, AckBeforeFsync=${check.violationCounts.AckBeforeFsync}, IssueBeforeSync=${check.violationCounts.IssueBeforeSync})`,
  );
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((err) => {
    console.error(`error: ${err.message}`);
    process.exit(1);
  });
}
