// Build-time SVG benchmark charts and Lean proof-status extractor (RFC-0014, RFC-0015).
// Zero external dependencies; emits strict-CSP SVG (no inline styles) with accessible aria-label text.

import { escape } from './markdown.mjs'

export const BENCH_SCHEMA = 'bloodline.bench/1'
export const WASM_GZIP_BUDGET_BYTES = 204_800

export function parseBenchDocument(raw) {
  const doc = typeof raw === 'string' ? JSON.parse(raw) : raw
  if (!doc || typeof doc !== 'object') {
    throw new Error('benchmark document must be a JSON object')
  }
  if (doc.schema !== BENCH_SCHEMA) {
    throw new Error(`unsupported benchmark schema: expected ${BENCH_SCHEMA}, got ${JSON.stringify(doc.schema)}`)
  }
  if (!Array.isArray(doc.results) || doc.results.length === 0) {
    throw new Error('benchmark document has no results')
  }
  return doc
}

export function parseAuditTheorems(auditLeanSource) {
  const theorems = []
  for (const match of auditLeanSource.matchAll(/^#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)) {
    const fullName = match[1]
    const parts = fullName.split('.')
    const shortName = parts[parts.length - 1]
    const group = parts.length >= 3 && parts[1] === 'Proofs' ? parts[2] : parts[1] ?? 'Audit'
    theorems.push({ fullName, shortName, group })
  }
  if (theorems.length === 0) {
    throw new Error('spec/Bloodline/Audit.lean contains no audited theorems')
  }
  return theorems
}

export function parseGoldenSummary(goldenTsvSource) {
  const lines = goldenTsvSource.trim().split('\n').filter(Boolean)
  if (lines.length < 2) {
    throw new Error('conformance/golden.tsv has no data rows')
  }
  let totalRuns = 0
  let violationRuns = 0
  for (let i = 1; i < lines.length; i++) {
    const cols = lines[i].split('\t')
    if (cols.length < 9) continue
    totalRuns += 1
    if (cols[7] === 'violation') violationRuns += 1
  }
  return { totalRuns, violationRuns }
}

function fmtInt(n) {
  return Math.round(n).toLocaleString('en-US')
}

export function renderThroughputChartSvg(doc) {
  const workloads = ['raft3-calm', 'raft3-default', 'raft5-storm', 'vein1-storm']
  const pairs = workloads.map((w) => {
    const native = doc.results.find((r) => r.workload === w && r.target === 'native' && r.metric === 'events_per_sec')
    const wasm = doc.results.find((r) => r.workload === w && r.target === 'wasm' && r.metric === 'events_per_sec')
    if (!native || !wasm) throw new Error(`missing events_per_sec rows for workload ${w}`)
    return { workload: w, native, wasm }
  })

  const maxVal = Math.max(...pairs.flatMap((p) => [p.native.q3, p.wasm.q3, p.native.median, p.wasm.median]))
  const width = 760
  const left = 132
  const right = 130
  const plotW = width - left - right
  const rowH = 54
  const top = 28
  const height = top + pairs.length * rowH + 24
  const xFor = (v) => left + (v / maxVal) * plotW

  const ariaParts = pairs.map(
    (p) => `${p.workload}: native ${fmtInt(p.native.median)} events/s, wasm ${fmtInt(p.wasm.median)} events/s`,
  )
  const ariaLabel = `Native versus WebAssembly throughput in events per second (${ariaParts.join('; ')})`

  const svgParts = [
    `<svg class="bench-chart" viewBox="0 0 ${width} ${height}" role="img" aria-label="${escape(ariaLabel)}">`,
    `<title>${escape(ariaLabel)}</title>`,
    `<text x="${left}" y="16" class="chart-legend">Solid: native (median with Q1-Q3 whisker) · Hatched: WebAssembly</text>`,
  ]

  pairs.forEach((p, idx) => {
    const y0 = top + idx * rowH
    svgParts.push(`<text x="${left - 10}" y="${y0 + 25}" text-anchor="end" class="chart-label">${escape(p.workload)}</text>`)

    // Native bar + IQR whisker
    const nW = Math.max(2, xFor(p.native.median) - left)
    svgParts.push(`<rect x="${left}" y="${y0 + 6}" width="${nW.toFixed(1)}" height="14" class="bar-native"></rect>`)
    svgParts.push(`<line x1="${xFor(p.native.q1).toFixed(1)}" y1="${y0 + 13}" x2="${xFor(p.native.q3).toFixed(1)}" y2="${y0 + 13}" class="bar-whisker"></line>`)
    svgParts.push(`<text x="${(left + nW + 6).toFixed(1)}" y="${y0 + 17}" class="chart-val">${escape(fmtInt(p.native.median))} /s</text>`)

    // Wasm bar + IQR whisker
    const wW = Math.max(2, xFor(p.wasm.median) - left)
    svgParts.push(`<rect x="${left}" y="${y0 + 24}" width="${wW.toFixed(1)}" height="14" class="bar-wasm"></rect>`)
    svgParts.push(`<line x1="${xFor(p.wasm.q1).toFixed(1)}" y1="${y0 + 31}" x2="${xFor(p.wasm.q3).toFixed(1)}" y2="${y0 + 31}" class="bar-whisker"></line>`)
    svgParts.push(`<text x="${(left + wW + 6).toFixed(1)}" y="${y0 + 35}" class="chart-val">${escape(fmtInt(p.wasm.median))} /s</text>`)
  })

  svgParts.push('</svg>')
  return svgParts.join('\n')
}

export function renderWasmBudgetGaugeSvg(doc) {
  const row = doc.results.find((r) => r.workload === 'module' && r.target === 'wasm' && r.metric === 'wasm_gzip_bytes')
  if (!row) throw new Error('missing module/wasm/wasm_gzip_bytes row')

  const bytes = row.median
  const pct = Math.min(100, (bytes / WASM_GZIP_BUDGET_BYTES) * 100)
  const width = 760
  const height = 74
  const left = 132
  const right = 130
  const barW = width - left - right
  const fillW = (pct / 100) * barW
  const ariaLabel = `Freestanding WebAssembly module gzip-9 size: ${fmtInt(bytes)} bytes of ${fmtInt(WASM_GZIP_BUDGET_BYTES)} byte budget (${pct.toFixed(1)}%)`

  return [
    `<svg class="bench-chart" viewBox="0 0 ${width} ${height}" role="img" aria-label="${escape(ariaLabel)}">`,
    `<title>${escape(ariaLabel)}</title>`,
    `<text x="${left - 10}" y="38" text-anchor="end" class="chart-label">wasm gzip-9</text>`,
    `<rect x="${left}" y="22" width="${barW}" height="22" class="gauge-track"></rect>`,
    `<rect x="${left}" y="22" width="${fillW.toFixed(1)}" height="22" class="bar-native"></rect>`,
    `<text x="${(left + barW + 8).toFixed(1)}" y="37" class="chart-val">${escape(`${(bytes / 1024).toFixed(1)} / 200 KiB (${pct.toFixed(1)}%)`)}</text>`,
    `</svg>`,
  ].join('\n')
}
