// Pure configuration control helpers for /play/ (RFC-0006, RFC-0014#page).
// Zero DOM access; runs identically in browser and Node.js tests.

import { PROTOCOL, makeProfile, validateConfig } from './config.js'
import { U64_MAX, encodeChaos, formatSeed } from './url.js'

export const PROTOCOL_OPTIONS = Object.freeze([
  { value: PROTOCOL.RAFT, label: 'Raft' },
  { value: PROTOCOL.VEIN, label: 'Vein' },
  { value: PROTOCOL.ECHO, label: 'Echo' },
])

export const PROFILE_OPTIONS = Object.freeze(['calm', 'default', 'storm'])

export function nodeOptionsForProtocol(protocol) {
  if (protocol === PROTOCOL.RAFT) return [3, 5]
  return [1, 2, 3, 4, 5, 6, 7, 8]
}

export function bugOptionsForProtocol(protocol) {
  if (protocol === PROTOCOL.RAFT) {
    return [
      { value: 0, label: 'None' },
      { value: 1, label: 'VoteAmnesia' },
      { value: 2, label: 'AckBeforeFsync' },
    ]
  }
  if (protocol === PROTOCOL.VEIN) {
    return [
      { value: 0, label: 'None' },
      { value: 1, label: 'IssueBeforeSync' },
    ]
  }
  return [{ value: 0, label: 'None' }]
}

export const PRIMARY_SLIDERS = Object.freeze([
  { field: 'drop_ppm', label: 'Packet drop', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'dup_ppm', label: 'Duplicate', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'reorder_ppm', label: 'Reorder rate', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'reorder_window_us', label: 'Reorder window', min: 1_000, max: 500_000, step: 1_000, unit: 'us' },
  { field: 'partition_ppm', label: 'Partition', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'crash_ppm', label: 'Node crash', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'clock_drift_ppm', label: 'Clock drift', min: 0, max: 100_000, step: 100, unit: 'drift' },
  { field: 'clock_jump_ppm', label: 'Clock jump', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'disk_lose_ppm', label: 'Disk sector lose', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'disk_tear_ppm', label: 'Disk sector tear', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'rollback_ppm', label: 'Disk rollback', min: 0, max: 1_000_000, step: 5_000, unit: 'ppm' },
  { field: 'max_events', label: 'Event budget', min: 100, max: 200_000, step: 1_000, unit: 'count' },
])

export const ADVANCED_FIELDS = Object.freeze([
  { field: 'epoch_us', label: 'Epoch (us)', min: 1_000, max: 60_000_000, step: 1_000 },
  { field: 'latency_min_us', label: 'Min latency (us)', min: 1, max: 10_000_000, step: 100 },
  { field: 'latency_max_us', label: 'Max latency (us)', min: 1, max: 10_000_000, step: 100 },
  { field: 'partition_asym_ppm', label: 'Asymmetric partition (ppm)', min: 0, max: 1_000_000, step: 5_000 },
  { field: 'downtime_max_us', label: 'Max downtime (us)', min: 1, max: 60_000_000, step: 1_000 },
  { field: 'clock_jump_max_us', label: 'Max clock jump (us)', min: 1, max: 60_000_000, step: 10_000 },
  { field: 'client_interval_us', label: 'Client interval (us, 0=off)', min: 0, max: 60_000_000, step: 1_000 },
])

export function formatSliderValue(value, unit) {
  if (unit === 'ppm') return `${(value / 10_000).toFixed(1)}%`
  if (unit === 'drift') return `${value} ppm`
  if (unit === 'us') return `${(value / 1_000).toFixed(0)} ms`
  return Number(value).toLocaleString('en-US')
}

export function applyProtocolChange(cfg, newProtocol) {
  const proto = Number(newProtocol)
  const validNodes = nodeOptionsForProtocol(proto)
  const defaultNodes = proto === PROTOCOL.VEIN ? 1 : 3
  const nodes = validNodes.includes(cfg.nodes) ? cfg.nodes : defaultNodes
  const rollback_ppm = proto === PROTOCOL.RAFT ? 0 : cfg.rollback_ppm
  return validateConfig({
    ...cfg,
    protocol: proto,
    nodes,
    bug: 0,
    rollback_ppm,
  })
}

export function applyProfilePreset(cfg, profileName) {
  const preset = makeProfile(cfg.protocol, profileName)
  const validNodes = nodeOptionsForProtocol(cfg.protocol)
  const nodes = validNodes.includes(cfg.nodes) ? cfg.nodes : preset.nodes
  return validateConfig({
    ...preset,
    nodes,
    bug: cfg.bug,
  })
}

export function applyFieldChange(cfg, field, rawValue) {
  const value = Math.trunc(Number(rawValue))
  const next = { ...cfg, [field]: value }

  if (field === 'protocol') {
    return applyProtocolChange(cfg, value)
  }
  if (next.protocol === PROTOCOL.RAFT && field === 'rollback_ppm') {
    next.rollback_ppm = 0
  }
  if (field === 'latency_min_us' && next.latency_min_us > next.latency_max_us) {
    next.latency_max_us = next.latency_min_us
  }
  if (field === 'latency_max_us' && next.latency_max_us < next.latency_min_us) {
    next.latency_min_us = next.latency_max_us
  }
  if (field === 'client_interval_us' && next.client_interval_us > 0 && next.client_interval_us < 100) {
    next.client_interval_us = 100
  }
  return validateConfig(next)
}

export function nextSeed(seed) {
  return (seed + 1n) & U64_MAX
}

export function formatCliReplayCommand(seed, cfg) {
  const seedStr = typeof seed === 'bigint' ? formatSeed(seed) : String(seed)
  return `bloodline replay --chaos ${encodeChaos(cfg)} --seed ${seedStr}`
}
