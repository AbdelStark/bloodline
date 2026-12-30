#!/usr/bin/env node
// Compare a current `bloodline.bench/1` result document against `bench/baseline.json`
// per RFC-0015#gates. Zero external dependencies; Node.js 24 built-ins only.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { validateBenchDoc } from './wasm.mjs';

export const MAX_WASM_GZIP_BYTES = 204_800;
export const WASM_SIZE_WARN_PCT = 10;
export const THROUGHPUT_DROP_WARN_PCT = 20;

const THROUGHPUT_METRICS = new Set(['events_per_sec', 'sim_hours_per_sec']);

function keyOf(r) {
  return `${r.workload}|${r.target}|${r.metric}`;
}

/**
 * Compare `current` against `baseline` per RFC-0015#gates:
 *  - Hard fail (`hardFailures`): `wasm_gzip_bytes > 204,800`
 *  - Warning (`warnings`):
 *    - `wasm_gzip_bytes` increased by > 10% over baseline
 *    - throughput (`events_per_sec` / `sim_hours_per_sec`) median dropped by > 20%
 *      with non-overlapping IQRs (`cur.q3 < base.q1`), when CPU models match
 *    - `trace_hash` differs from baseline (refuses comparison for that metric; baseline must be renewed)
 *  - Note (`notes`):
 *    - Baseline CPU differs from current CPU: throughput comparison skipped
 */
export function compareBenchDocs(baseline, current) {
  const baseErrs = validateBenchDoc(baseline);
  if (baseErrs.length > 0) {
    throw new Error(`invalid baseline document: ${baseErrs.join('; ')}`);
  }
  const curErrs = validateBenchDoc(current);
  if (curErrs.length > 0) {
    throw new Error(`invalid current document: ${curErrs.join('; ')}`);
  }

  const hardFailures = [];
  const warnings = [];
  const notes = [];
  const rows = [];

  const sameCpu = baseline.runner.cpu === current.runner.cpu;
  if (!sameCpu) {
    notes.push(
      `throughput comparison skipped: runner CPU '${current.runner.cpu}' differs from baseline CPU '${baseline.runner.cpu}'`
    );
  }

  const baseMap = new Map();
  for (const r of baseline.results) {
    baseMap.set(keyOf(r), r);
  }

  for (const cur of current.results) {
    const k = keyOf(cur);
    const base = baseMap.get(k) || null;
    let status = 'OK';
    let deltaPct = null;

    if (cur.metric === 'wasm_gzip_bytes') {
      if (cur.median > MAX_WASM_GZIP_BYTES) {
        status = 'FAIL';
        hardFailures.push(
          `wasm_gzip_bytes ${cur.median} exceeds hard gate ${MAX_WASM_GZIP_BYTES}`
        );
      }
      if (base && base.median > 0) {
        deltaPct = ((cur.median - base.median) / base.median) * 100;
        if (deltaPct > WASM_SIZE_WARN_PCT && status !== 'FAIL') {
          status = 'WARN';
          warnings.push(
            `wasm_gzip_bytes grew by +${deltaPct.toFixed(1)}% (${base.median} -> ${cur.median}, threshold +${WASM_SIZE_WARN_PCT}%)`
          );
        }
      }
      rows.push({
        workload: cur.workload,
        target: cur.target,
        metric: cur.metric,
        unit: cur.unit,
        baseMedian: base ? base.median : null,
        curMedian: cur.median,
        deltaPct,
        status,
      });
      continue;
    }

    if (!base) {
      status = 'NEW';
      rows.push({
        workload: cur.workload,
        target: cur.target,
        metric: cur.metric,
        unit: cur.unit,
        baseMedian: null,
        curMedian: cur.median,
        deltaPct: null,
        status,
      });
      continue;
    }

    if (base.trace_hash !== cur.trace_hash) {
      status = 'HASH_MISMATCH';
      warnings.push(
        `${cur.workload} (${cur.target} ${cur.metric}): trace_hash differs from baseline (${base.trace_hash} -> ${cur.trace_hash}); comparison refused, renew baseline`
      );
      rows.push({
        workload: cur.workload,
        target: cur.target,
        metric: cur.metric,
        unit: cur.unit,
        baseMedian: base.median,
        curMedian: cur.median,
        deltaPct: null,
        status,
      });
      continue;
    }

    if (THROUGHPUT_METRICS.has(cur.metric)) {
      if (!sameCpu) {
        status = 'SKIP_CPU';
      } else if (base.median > 0) {
        deltaPct = ((cur.median - base.median) / base.median) * 100;
        const dropPct = -deltaPct;
        const nonOverlappingIqr = cur.q3 < base.q1;
        if (dropPct > THROUGHPUT_DROP_WARN_PCT && nonOverlappingIqr) {
          status = 'WARN';
          warnings.push(
            `${cur.workload} (${cur.target} ${cur.metric}): median dropped ${dropPct.toFixed(1)}% with non-overlapping IQRs (cur q3=${cur.q3} < base q1=${base.q1})`
          );
        }
      }
    } else if (base.median > 0) {
      deltaPct = ((cur.median - base.median) / base.median) * 100;
    }

    rows.push({
      workload: cur.workload,
      target: cur.target,
      metric: cur.metric,
      unit: cur.unit,
      baseMedian: base.median,
      curMedian: cur.median,
      deltaPct,
      status,
    });
  }

  return {
    ok: hardFailures.length === 0,
    sameCpu,
    hardFailures,
    warnings,
    notes,
    rows,
  };
}

export function formatComparisonMarkdown(baseline, current, result) {
  const lines = [];
  lines.push('## Benchmark comparison');
  lines.push('');
  lines.push(`- Baseline commit: \`${baseline.commit.slice(0, 12)}\` (${baseline.runner.os}/${baseline.runner.arch}, ${baseline.runner.cpu})`);
  lines.push(`- Current commit: \`${current.commit.slice(0, 12)}\` (${current.runner.os}/${current.runner.arch}, ${current.runner.cpu})`);
  lines.push('');

  if (result.notes.length > 0) {
    for (const n of result.notes) {
      lines.push(`> Note: ${n}`);
    }
    lines.push('');
  }

  lines.push('| Workload | Target | Metric | Baseline | Current | Delta | Status |');
  lines.push('|---|---|---|---:|---:|---:|---|');
  for (const r of result.rows) {
    const baseStr = r.baseMedian === null ? 'n/a' : `${r.baseMedian} ${r.unit}`;
    const curStr = `${r.curMedian} ${r.unit}`;
    const deltaStr =
      r.deltaPct === null
        ? 'n/a'
        : `${r.deltaPct >= 0 ? '+' : ''}${r.deltaPct.toFixed(1)}%`;
    lines.push(
      `| ${r.workload} | ${r.target} | ${r.metric} | ${baseStr} | ${curStr} | ${deltaStr} | ${r.status} |`
    );
  }
  lines.push('');

  if (result.warnings.length > 0) {
    lines.push('### Warnings');
    lines.push('');
    for (const w of result.warnings) lines.push(`- ${w}`);
    lines.push('');
  }

  if (result.hardFailures.length > 0) {
    lines.push('### Hard failures');
    lines.push('');
    for (const f of result.hardFailures) lines.push(`- ${f}`);
    lines.push('');
  }

  return lines.join('\n');
}

function parseArgs(argv) {
  const positional = [];
  let summaryFile = process.env.GITHUB_STEP_SUMMARY || '';
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--summary-file') {
      if (i + 1 >= argv.length) throw new Error('missing value for --summary-file');
      summaryFile = argv[++i];
    } else if (a === '--help' || a === '-h') {
      return { help: true };
    } else {
      positional.push(a);
    }
  }
  if (positional.length !== 2) {
    throw new Error('usage: node bench/compare.mjs <baseline.json> <current.json> [--summary-file PATH]');
  }
  return { baselinePath: positional[0], currentPath: positional[1], summaryFile };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = parseArgs(process.argv.slice(2));
  if (args.help) {
    console.log('Usage: node bench/compare.mjs <baseline.json> <current.json> [--summary-file PATH]');
    process.exit(0);
  }
  const baseline = JSON.parse(fs.readFileSync(args.baselinePath, 'utf8'));
  const current = JSON.parse(fs.readFileSync(args.currentPath, 'utf8'));
  const result = compareBenchDocs(baseline, current);
  const md = formatComparisonMarkdown(baseline, current, result);
  console.log(md);
  if (args.summaryFile) {
    fs.appendFileSync(args.summaryFile, md + '\n');
  }
  if (!result.ok) {
    process.exit(1);
  }
}
