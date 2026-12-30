import test from 'node:test'
import assert from 'node:assert/strict'
import { PROTOCOL, makeProfile } from './play/config.js'
import { U64_MAX, decodeChaos, formatShareLink, parseShareLink } from './play/url.js'
import {
  ADVANCED_FIELDS,
  PRIMARY_SLIDERS,
  applyFieldChange,
  applyProfilePreset,
  applyProtocolChange,
  bugOptionsForProtocol,
  formatCliReplayCommand,
  nextSeed,
  nodeOptionsForProtocol,
} from './play/controls.js'

test('protocol transitions enforce valid node counts, reset bug, and zero rollback_ppm on Raft', () => {
  const veinWithRollback = applyFieldChange(makeProfile(PROTOCOL.VEIN, 'storm'), 'rollback_ppm', 400_000)
  assert.equal(veinWithRollback.rollback_ppm, 400_000)
  assert.equal(veinWithRollback.nodes, 1)

  const switchedToRaft = applyProtocolChange(veinWithRollback, PROTOCOL.RAFT)
  assert.equal(switchedToRaft.protocol, PROTOCOL.RAFT)
  assert.equal(switchedToRaft.nodes, 3)
  assert.equal(switchedToRaft.bug, 0)
  assert.equal(switchedToRaft.rollback_ppm, 0)

  // Attempting to set rollback_ppm on Raft keeps it at 0.
  const raftRollback = applyFieldChange(switchedToRaft, 'rollback_ppm', 250_000)
  assert.equal(raftRollback.rollback_ppm, 0)

  assert.deepEqual(nodeOptionsForProtocol(PROTOCOL.RAFT), [3, 5])
  assert.deepEqual(nodeOptionsForProtocol(PROTOCOL.VEIN), [1, 2, 3, 4, 5, 6, 7, 8])
  assert.equal(bugOptionsForProtocol(PROTOCOL.RAFT).length, 3)
  assert.equal(bugOptionsForProtocol(PROTOCOL.VEIN).length, 2)
  assert.equal(bugOptionsForProtocol(PROTOCOL.ECHO).length, 1)
})

test('profile presets update chaos rates while preserving valid node count and bug selection', () => {
  const raft5Bug = applyFieldChange(applyFieldChange(makeProfile(PROTOCOL.RAFT, 'default'), 'nodes', 5), 'bug', 2)
  const storm = applyProfilePreset(raft5Bug, 'storm')
  assert.equal(storm.nodes, 5)
  assert.equal(storm.bug, 2)
  assert.equal(storm.drop_ppm, 100_000)
  assert.equal(storm.crash_ppm, 200_000)

  const calm = applyProfilePreset(storm, 'calm')
  assert.equal(calm.nodes, 5)
  assert.equal(calm.bug, 2)
  assert.equal(calm.drop_ppm, 0)
  assert.equal(calm.crash_ppm, 0)
})

test('every primary slider and advanced config field round-trips through share links', () => {
  let cfg = makeProfile(PROTOCOL.VEIN, 'default')
  const seed = 9876543210123456789n

  for (const spec of PRIMARY_SLIDERS) {
    const testVal = Math.min(spec.max, Math.max(spec.min, spec.min + spec.step * 3))
    cfg = applyFieldChange(cfg, spec.field, testVal)
    const link = formatShareLink({ seed, config: cfg })
    const parsed = parseShareLink(link)
    assert.equal(parsed.seed, seed)
    assert.deepEqual(parsed.config, cfg, `round-trip mismatch for primary slider ${spec.field}`)
  }

  for (const spec of ADVANCED_FIELDS) {
    const testVal = spec.field === 'client_interval_us'
      ? 5_000
      : Math.min(spec.max, Math.max(spec.min, spec.min + spec.step * 2))
    cfg = applyFieldChange(cfg, spec.field, testVal)
    const link = formatShareLink({ seed, config: cfg })
    const parsed = parseShareLink(link)
    assert.deepEqual(parsed.config, cfg, `round-trip mismatch for advanced field ${spec.field}`)
  }
})

test('formatCliReplayCommand emits a valid bloodline replay --chaos command and nextSeed wraps u64', () => {
  const cfg = applyFieldChange(makeProfile(PROTOCOL.RAFT, 'storm'), 'bug', 1)
  const cmd = formatCliReplayCommand(42n, cfg)
  const match = cmd.match(/^bloodline replay --chaos ([A-Za-z0-9_-]{107}) --seed 42$/)
  assert.ok(match, `unexpected CLI command format: ${cmd}`)
  assert.deepEqual(decodeChaos(match[1]).config, cfg)

  assert.equal(nextSeed(41n), 42n)
  assert.equal(nextSeed(U64_MAX), 0n)
})
