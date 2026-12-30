// What build.mjs needs to know about this project.
import { escape } from './markdown.mjs'
import {
  parseAuditTheorems,
  parseBenchDocument,
  parseGoldenSummary,
  renderThroughputChartSvg,
  renderWasmBudgetGaugeSvg,
} from './charts.mjs'

const summary = 'Deterministic simulation testing for distributed protocols, in Blood and Lean 4. One seed holds the whole run, including the crash. Look at real recorded runs.'

function formatInt(n) {
  return Math.round(n).toLocaleString('en-US')
}

function formatMetric(row) {
  if (row.unit === '1/s') return `${formatInt(row.median)} events/s`
  if (row.unit === 'h/s') return `${row.median.toFixed(2)} sim h/s`
  if (row.unit === 'ms') return `${Math.round(row.median)} ms`
  if (row.unit === 'B') {
    if (row.median >= 1024 * 1024) return `${(row.median / (1024 * 1024)).toFixed(1)} MiB`
    return `${(row.median / 1024).toFixed(1)} KiB`
  }
  return `${row.median} ${row.unit}`
}

function formatSpread(row) {
  if (row.q1 === row.q3) return 'single sample'
  if (row.unit === '1/s') return `${formatInt(row.q1)} to ${formatInt(row.q3)}`
  if (row.unit === 'h/s') return `${row.q1.toFixed(2)} to ${row.q3.toFixed(2)}`
  if (row.unit === 'ms') return `${Math.round(row.q1)} to ${Math.round(row.q3)} ms`
  return `${formatInt(row.q1)} to ${formatInt(row.q3)} ${row.unit}`
}

function loadArtifactValues(read, fail) {
  let baseline
  try {
    baseline = parseBenchDocument(read('bench/baseline.json'))
  } catch (err) {
    fail(err.message)
  }
  const lookup = (workload, target, metric) => {
    const row = baseline.results.find((r) => r.workload === workload && r.target === target && r.metric === metric)
    if (!row) fail(`bench/baseline.json is missing ${target}/${workload}/${metric}`)
    return row
  }

  const raft3CalmNative = lookup('raft3-calm', 'native', 'events_per_sec')
  const raft3DefaultNative = lookup('raft3-default', 'native', 'events_per_sec')
  const raft5StormNative = lookup('raft5-storm', 'native', 'events_per_sec')
  const vein1StormNative = lookup('vein1-storm', 'native', 'events_per_sec')
  const raft3DefaultWasm = lookup('raft3-default', 'wasm', 'events_per_sec')
  const wasmGzip = lookup('module', 'wasm', 'wasm_gzip_bytes')
  const shrinkVote = lookup('shrink-vote-amnesia', 'native', 'shrink_ms')
  const shrinkFsync = lookup('shrink-ack-before-fsync', 'native', 'shrink_ms')

  const runner = baseline.runner ?? {}
  const runnerLabel = `${runner.cpu ?? 'unknown CPU'}, ${runner.os ?? 'unknown OS'} ${runner.arch ?? ''}`.trim()
  const benchCommit = String(baseline.commit ?? '').slice(0, 7)

  const tableRows = baseline.results.map((row) =>
    `<tr><td><code>${escape(row.workload)}</code></td><td>${escape(row.target)}</td><td><code>${escape(row.metric)}</code></td><td>${escape(formatMetric(row))}</td><td>${escape(formatSpread(row))}</td><td><code>${escape(row.trace_hash)}</code></td></tr>`
  ).join('\n')

  const theorems = parseAuditTheorems(read('spec/Bloodline/Audit.lean'))
  const theoremRows = theorems.map((t) =>
    `<tr><td>${escape(t.group)}</td><td><code>${escape(t.fullName)}</code></td><td>Standard axioms only (no <code>sorry</code>)</td></tr>`
  ).join('\n')
  const golden = parseGoldenSummary(read('conformance/golden.tsv'))

  return {
    bench_raft3_calm_eps: formatInt(raft3CalmNative.median),
    bench_raft3_default_eps: formatInt(raft3DefaultNative.median),
    bench_raft5_storm_eps: formatInt(raft5StormNative.median),
    bench_vein1_storm_eps: formatInt(vein1StormNative.median),
    bench_wasm_raft3_default_eps: formatInt(raft3DefaultWasm.median),
    bench_wasm_gzip_kib: (wasmGzip.median / 1024).toFixed(1),
    bench_wasm_gzip_bytes: formatInt(wasmGzip.median),
    bench_shrink_vote_ms: String(Math.round(shrinkVote.median)),
    bench_shrink_fsync_ms: String(Math.round(shrinkFsync.median)),
    bench_runner: escape(runnerLabel),
    bench_toolchain: escape(String(baseline.toolchain ?? '')),
    bench_commit: escape(benchCommit),
    bench_commit_full: escape(String(baseline.commit ?? '')),
    bench_rows: tableRows,
    bench_throughput_svg: renderThroughputChartSvg(baseline),
    bench_wasm_gauge_svg: renderWasmBudgetGaugeSvg(baseline),
    proof_theorem_count: String(theorems.length),
    proof_theorem_rows: theoremRows,
    golden_run_count: String(golden.totalRuns),
    golden_violation_count: String(golden.violationRuns),
  }
}

export default {
  name: 'bloodline',
  description: summary,
  ground: 'ink',
  warning: ['Pre-alpha.', 'A development and testing tool. Do not use it in production clusters, and do not use its reference protocols to protect real data or keys.'],
  status: 'pre-alpha, v0.1 in development',
  nav: [['Play', 'play/index.html'], ['Docs', 'docs/index.html'], ['Benchmarks', 'benchmarks/index.html'], ['Status', 'docs/status.html']],
  copy: [['site/emit/out', 'recordings'], ['bench/baseline.json', 'data/baseline.json'], ['site/play', 'play']],
  modules: ['play/engine/v1/bloodline.wasm'],
  values: loadArtifactValues,
  pages: [
    { file: 'index.html', out: 'index.html', title: 'bloodline: one seed, the whole history', className: 'landing', description: summary,
      css: ['theme.css', 'landing.css'], scripts: ['recorder.mjs'], plainHeader: true },
    { file: 'play.html', out: 'play/index.html', nav: 'Play', title: 'Play · bloodline', className: 'docs',
      description: 'Run seeded simulations, inspect cluster topology, scrub timelines, and replay failing seeds in bloodline.',
      css: ['docs.css', 'theme.css', 'play.css'], scripts: ['./app.js'], plainHeader: true },
    { file: 'benchmarks.html', out: 'benchmarks/index.html', nav: 'Benchmarks', title: 'Benchmarks · bloodline', className: 'docs',
      description: 'Measured native and WebAssembly throughput, shrink times, and module size from bench/baseline.json.',
      css: ['docs.css', 'theme.css'], plainHeader: false },
  ],
  docs: [
    { title: 'Guides', pages: [
      ['site/docs/index.md', 'index'], ['site/docs/start.md', 'start'], ['site/docs/reading-a-recording.md', 'reading-a-recording'],
      ['site/docs/faults-and-monitors.md', 'faults-and-monitors'], ['site/docs/lean-specification.md', 'lean-specification'],
      ['site/docs/status.md', 'status'], ['CONTRIBUTING.md', 'contributing'], ['SECURITY.md', 'security'],
    ] },
    { title: 'Developer guides', folder: 'docs/guide', out: 'guide' },
    { title: 'Specification', folder: 'docs/spec', out: 'spec' },
    { title: 'Design records', folder: 'docs/rfcs', out: 'rfcs' },
    { title: 'Reference', pages: [['CHANGELOG.md', 'changelog']] },
  ],
}
