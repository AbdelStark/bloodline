import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PROTOCOL, encodeConfig, makeProfile } from './play/config.js'
import { WasmEngine } from './play/engine.js'
import { RECORD_KIND, decodeLog } from './play/log.js'
import {
  DEFAULT_SNAPSHOT_INTERVAL,
  applyRecord,
  blockedLinks,
  buildTimeline,
  initialState,
  reduceTo,
} from './play/reducer.js'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const wasmPath = join(root, 'site/play/engine/v1/bloodline.wasm')

test('stateAt via snapshots equals linear fold from start for EVERY index of a real golden Raft log', async () => {
  assert.ok(existsSync(wasmPath), `missing ${wasmPath}`)
  const engine = await WasmEngine.fromBytes(readFileSync(wasmPath))

  // Run Raft storm with planted ack-before-fsync bug on seed 118 (crashes, partitions, elections, violation).
  const cfg = { ...makeProfile(PROTOCOL.RAFT, 'storm'), bug: 2, max_events: 5000 }
  const res = await engine.run(118n, encodeConfig(cfg))
  assert.equal(res.ok, true)

  const decoded = decodeLog(res.log)
  assert.ok(decoded.records.length > 500, `expected >500 records, got ${decoded.records.length}`)

  // Use snapshotInterval = 100 so multiple snapshots are crossed even on a short violation run,
  // and verify EVERY SINGLE index i in [0, records.length - 1] matches a linear fold from start!
  const timeline = buildTimeline(decoded, { snapshotInterval: 100 })
  assert.ok(timeline.snapshotCount >= 5)

  const linear = initialState(decoded.header)
  for (let i = 0; i < decoded.records.length; i++) {
    applyRecord(linear, decoded.records[i])
    const viaSnapshot = timeline.stateAt(i)
    assert.deepEqual(viaSnapshot, linear, `state mismatch at record index ${i}`)
  }

  // Also test default snapshot interval (1,000) on boundary indices.
  const defaultTimeline = buildTimeline(decoded)
  assert.equal(defaultTimeline.snapshotInterval, DEFAULT_SNAPSHOT_INTERVAL)
  for (const idx of [0, 1, Math.min(999, decoded.records.length - 1), decoded.records.length - 1]) {
    assert.deepEqual(defaultTimeline.stateAt(idx), reduceTo(decoded.header, decoded.records, idx))
  }

  // Confirm violation was captured in finalState.
  assert.ok(defaultTimeline.finalState.violation !== null, 'expected planted bug violation in seed 118')
  assert.equal(defaultTimeline.finalState.endReason, 'Violation')
})

test('blockedLinks decodes src*8+dst partition bitmask accurately', () => {
  // Block 0 -> 2 (bit 2) and 2 -> 1 (bit 17).
  const mask = (1n << 2n) | (1n << 17n)
  assert.deepEqual(blockedLinks(mask, 3), [
    { from: 0, to: 2 },
    { from: 2, to: 1 },
  ])
})

test('scrubbing a 200,000-record log stays well under the 50 ms budget per seek', () => {
  const header = { version: 1, flags: 0, seed: 7n, config: makeProfile(PROTOCOL.RAFT, 'default') }
  const count = 200_000
  const records = new Array(count)
  for (let i = 0; i < count - 1; i++) {
    const kind = i % 5 === 0
      ? RECORD_KIND.Send
      : i % 5 === 1
        ? RECORD_KIND.Deliver
        : i % 5 === 2
          ? RECORD_KIND.Observe
          : i % 5 === 3
            ? RECORD_KIND.Fault
            : RECORD_KIND.Epoch
    records[i] = {
      index: i,
      time_us: BigInt(i * 10),
      kind,
      node: i % 3,
      peer: (i + 1) % 3,
      tag: kind === RECORD_KIND.Observe ? 3 : kind === RECORD_KIND.Fault ? 1 : 0,
      aux: (i % 10) + 1,
      a: BigInt(Math.floor(i / 5) + 1),
      b: kind === RECORD_KIND.Epoch ? 4n : 0n,
    }
  }
  records[count - 1] = {
    index: count - 1,
    time_us: BigInt(count * 10),
    kind: RECORD_KIND.End,
    node: 255,
    peer: 255,
    tag: 0,
    aux: 0,
    a: BigInt(count),
    b: BigInt(count - 1),
  }

  const timeline = buildTimeline({ header, records })
  assert.equal(timeline.snapshotCount, 200)

  // Measure worst-case seeks (index % 1000 === 999 -> full 999-record replay from snapshot).
  const targets = [999, 50_999, 100_999, 150_999, 199_999]
  let maxSeekMs = 0
  for (const target of targets) {
    const t0 = performance.now()
    const st = timeline.stateAt(target)
    const dt = performance.now() - t0
    if (dt > maxSeekMs) maxSeekMs = dt
    assert.equal(st.cursor, target)
  }

  // Budget from docs/spec/08-performance-budget.md is 50 ms per scrub seek.
  assert.ok(maxSeekMs < 50, `worst-case scrub seek ${maxSeekMs.toFixed(2)} ms exceeded 50 ms budget`)
})
