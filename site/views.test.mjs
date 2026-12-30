import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PROTOCOL, encodeConfig, makeProfile } from './play/config.js'
import { WasmEngine } from './play/engine.js'
import { decodeLog } from './play/log.js'
import {
  MARKER_GLYPH,
  ROLE_BADGE,
  computeRecordWindow,
  computeTopologyLayout,
  extractTimelineMarkers,
} from './play/views.js'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const wasmPath = join(root, 'site/play/engine/v1/bloodline.wasm')

test('computeTopologyLayout places 1, 3, 5, and 8 nodes distinctly inside the viewport', () => {
  for (const count of [1, 3, 5, 8]) {
    const layout = computeTopologyLayout(count, 560, 340)
    assert.equal(layout.nodes.length, count)
    const seen = new Set()
    for (const n of layout.nodes) {
      assert.ok(n.x > 0 && n.x < 560, `x out of bounds for count=${count}: ${n.x}`)
      assert.ok(n.y > 0 && n.y < 340, `y out of bounds for count=${count}: ${n.y}`)
      const key = `${n.x},${n.y}`
      assert.equal(seen.has(key), false, `duplicate position ${key} for count=${count}`)
      seen.add(key)
    }
  }
})

test('computeRecordWindow bounds rows around cursor and supports kind/node filters', () => {
  const records = Array.from({ length: 200_000 }, (_, i) => ({
    index: i,
    kindName: i % 10 === 0 ? 'Fault' : 'Send',
    node: i % 3,
    peer: (i + 1) % 3,
  }))

  const win = computeRecordWindow(records, 100_000, { radius: 12 })
  assert.equal(win.rows.length, 25)
  assert.equal(win.rows[0].index, 99_988)
  assert.equal(win.rows[12].index, 100_000)
  assert.equal(win.rows[24].index, 100_012)

  const filtered = computeRecordWindow(records, 1_000, { radius: 5, kindFilter: 'Fault', nodeFilter: '1' })
  assert.ok(filtered.rows.length > 0 && filtered.rows.length <= 11)
  for (const r of filtered.rows) {
    assert.equal(r.kindName, 'Fault')
    assert.ok(r.node === 1 || r.peer === 1)
  }
})

test('extractTimelineMarkers distinguishes boots, crashes, elections, faults, and violations with non-color glyphs', async () => {
  assert.ok(existsSync(wasmPath), `missing ${wasmPath}`)
  const engine = await WasmEngine.fromBytes(readFileSync(wasmPath))
  const cfg = { ...makeProfile(PROTOCOL.RAFT, 'storm'), bug: 2, max_events: 5000 }
  const res = await engine.run(118n, encodeConfig(cfg))
  assert.equal(res.ok, true)

  const decoded = decodeLog(res.log)
  const { markers, leftPad, rightPad, width } = extractTimelineMarkers(decoded.records, cfg.nodes, 900)
  assert.ok(markers.length > 10)

  const types = new Set(markers.map((m) => m.type))
  assert.ok(types.has('boot'), 'expected boot markers')
  assert.ok(types.has('crash'), 'expected crash markers')
  assert.ok(types.has('leader'), 'expected leader markers')
  assert.ok(types.has('fault'), 'expected fault markers')
  assert.ok(types.has('violation'), 'expected violation marker')

  // Distinct text glyphs/badges so roles and faults are distinguishable without color.
  assert.equal(new Set(Object.values(MARKER_GLYPH)).size, Object.keys(MARKER_GLYPH).length)
  assert.equal(new Set(Object.values(ROLE_BADGE)).size, Object.keys(ROLE_BADGE).length)

  for (const m of markers) {
    assert.ok(m.x >= leftPad && m.x <= width - rightPad, `marker x out of bounds: ${m.x}`)
  }
})

test('all site/play/*.js modules avoid innerHTML and play.css respects prefers-reduced-motion', () => {
  const playDir = join(root, 'site/play')
  const jsFiles = readdirSync(playDir).filter((f) => f.endsWith('.js'))
  assert.ok(jsFiles.length >= 6)

  for (const file of jsFiles) {
    const src = readFileSync(join(playDir, file), 'utf8')
    assert.equal(/\.innerHTML\b|\.outerHTML\b|insertAdjacentHTML\b|document\.write\b|\beval\s*\(/.test(src), false, `unsafe DOM sink in ${file}`)
  }

  const css = readFileSync(join(root, 'site/assets/play.css'), 'utf8')
  assert.ok(css.includes('prefers-reduced-motion: reduce'), 'play.css must respect prefers-reduced-motion')
})
