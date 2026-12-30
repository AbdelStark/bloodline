// RFC-0006 version 1 configuration codec (80 bytes, little-endian).
// Zero external dependencies; runs identically in browsers and Node.js.

export const CONFIG_BYTES = 80
export const CONFIG_VERSION = 1

export const PROTOCOL = Object.freeze({
  RAFT: 1,
  VEIN: 2,
  ECHO: 3,
})

export const PROTOCOL_NAME = Object.freeze({
  1: 'raft',
  2: 'vein',
  3: 'echo',
})

export const BUG_NAME = Object.freeze({
  1: Object.freeze({ 0: 'none', 1: 'vote-amnesia', 2: 'ack-before-fsync' }),
  2: Object.freeze({ 0: 'none', 1: 'issue-before-sync' }),
  3: Object.freeze({ 0: 'none' }),
})

export class ConfigError extends Error {
  constructor(code, message, details = {}) {
    super(message)
    this.name = 'ConfigError'
    this.code = code
    Object.assign(this, details)
  }
}

function checkInt(offset, value, lo, hi) {
  if (typeof value !== 'number' || !Number.isInteger(value) || value < lo || value > hi) {
    throw new ConfigError('OutOfRange', `config field at offset ${offset} out of range [${lo}, ${hi}]: ${value}`, {
      offset,
      value,
    })
  }
}

export function validateConfig(c) {
  if (!c || typeof c !== 'object') {
    throw new ConfigError('Length', 'config must be an object', { got: 0 })
  }
  if (c.version !== CONFIG_VERSION) {
    throw new ConfigError('Version', `unsupported config version: ${c.version}`, { got: c.version })
  }
  if (c.protocol !== 1 && c.protocol !== 2 && c.protocol !== 3) {
    throw new ConfigError('UnknownProtocol', `unknown protocol code: ${c.protocol}`, { got: c.protocol })
  }
  const maxBug = c.protocol === 1 ? 2 : c.protocol === 2 ? 1 : 0
  if (typeof c.bug !== 'number' || !Number.isInteger(c.bug) || c.bug < 0 || c.bug > maxBug) {
    throw new ConfigError('UnknownBug', `unknown bug code ${c.bug} for protocol ${c.protocol}`, {
      protocol: c.protocol,
      got: c.bug,
    })
  }
  if (c.protocol === 1) {
    if (c.nodes !== 3 && c.nodes !== 5) {
      throw new ConfigError('OutOfRange', `raft nodes must be 3 or 5, got ${c.nodes}`, {
        offset: 3,
        value: c.nodes,
      })
    }
  } else {
    checkInt(3, c.nodes, 1, 8)
  }

  checkInt(4, c.max_events, 1, 10_000_000)
  checkInt(8, c.epoch_us, 1_000, 60_000_000)
  checkInt(12, c.latency_min_us, 1, 10_000_000)
  checkInt(16, c.latency_max_us, 1, 10_000_000)
  if (c.latency_min_us > c.latency_max_us) {
    throw new ConfigError('OutOfRange', `latency_min_us (${c.latency_min_us}) > latency_max_us (${c.latency_max_us})`, {
      offset: 16,
      value: c.latency_max_us,
    })
  }
  checkInt(20, c.drop_ppm, 0, 1_000_000)
  checkInt(24, c.dup_ppm, 0, 1_000_000)
  checkInt(28, c.reorder_ppm, 0, 1_000_000)
  checkInt(32, c.reorder_window_us, 1, 60_000_000)
  checkInt(36, c.partition_ppm, 0, 1_000_000)
  checkInt(40, c.partition_asym_ppm, 0, 1_000_000)
  checkInt(44, c.crash_ppm, 0, 1_000_000)
  checkInt(48, c.downtime_max_us, 1, 60_000_000)
  checkInt(52, c.clock_drift_ppm, 0, 100_000)
  checkInt(56, c.clock_jump_ppm, 0, 1_000_000)
  checkInt(60, c.clock_jump_max_us, 1, 60_000_000)
  checkInt(64, c.disk_lose_ppm, 0, 1_000_000)
  checkInt(68, c.disk_tear_ppm, 0, 1_000_000)
  checkInt(72, c.rollback_ppm, 0, 1_000_000)
  if (c.protocol === 1 && c.rollback_ppm !== 0) {
    throw new ConfigError('OutOfRange', `raft rollback_ppm must be 0, got ${c.rollback_ppm}`, {
      offset: 72,
      value: c.rollback_ppm,
    })
  }
  if (
    typeof c.client_interval_us !== 'number' ||
    !Number.isInteger(c.client_interval_us) ||
    (c.client_interval_us !== 0 && (c.client_interval_us < 100 || c.client_interval_us > 60_000_000))
  ) {
    throw new ConfigError('OutOfRange', `client_interval_us must be 0 or in [100, 60000000], got ${c.client_interval_us}`, {
      offset: 76,
      value: c.client_interval_us,
    })
  }
  return c
}

export function makeProfile(protocol, profileName) {
  const proto = typeof protocol === 'string'
    ? ({ raft: 1, vein: 2, echo: 3 }[protocol] ?? -1)
    : protocol
  if (proto !== 1 && proto !== 2 && proto !== 3) {
    throw new ConfigError('UnknownProtocol', `unknown protocol: ${protocol}`, { got: proto })
  }
  const nodes = proto === 2 ? 1 : 3
  const base = {
    version: CONFIG_VERSION,
    protocol: proto,
    bug: 0,
    nodes,
    max_events: 20_000,
    epoch_us: 500_000,
    latency_min_us: 1_000,
    latency_max_us: 10_000,
    downtime_max_us: 300_000,
    clock_jump_max_us: 5_000_000,
    rollback_ppm: 0,
    client_interval_us: 20_000,
  }
  if (profileName === 'calm') {
    return validateConfig({
      ...base,
      drop_ppm: 0,
      dup_ppm: 0,
      reorder_ppm: 0,
      reorder_window_us: 20_000,
      partition_ppm: 0,
      partition_asym_ppm: 0,
      crash_ppm: 0,
      clock_drift_ppm: 0,
      clock_jump_ppm: 0,
      disk_lose_ppm: 0,
      disk_tear_ppm: 0,
    })
  }
  if (profileName === 'default') {
    return validateConfig({
      ...base,
      drop_ppm: 10_000,
      dup_ppm: 5_000,
      reorder_ppm: 20_000,
      reorder_window_us: 20_000,
      partition_ppm: 100_000,
      partition_asym_ppm: 300_000,
      crash_ppm: 50_000,
      clock_drift_ppm: 200,
      clock_jump_ppm: 10_000,
      disk_lose_ppm: 300_000,
      disk_tear_ppm: 100_000,
    })
  }
  if (profileName === 'storm') {
    return validateConfig({
      ...base,
      drop_ppm: 100_000,
      dup_ppm: 50_000,
      reorder_ppm: 200_000,
      reorder_window_us: 50_000,
      partition_ppm: 300_000,
      partition_asym_ppm: 300_000,
      crash_ppm: 200_000,
      clock_drift_ppm: 10_000,
      clock_jump_ppm: 100_000,
      disk_lose_ppm: 500_000,
      disk_tear_ppm: 300_000,
    })
  }
  throw new ConfigError('OutOfRange', `unknown profile: ${profileName}`, { offset: 0, value: 0 })
}

export function encodeConfig(config) {
  validateConfig(config)
  const out = new Uint8Array(CONFIG_BYTES)
  const view = new DataView(out.buffer)
  view.setUint8(0, config.version)
  view.setUint8(1, config.protocol)
  view.setUint8(2, config.bug)
  view.setUint8(3, config.nodes)
  view.setUint32(4, config.max_events, true)
  view.setUint32(8, config.epoch_us, true)
  view.setUint32(12, config.latency_min_us, true)
  view.setUint32(16, config.latency_max_us, true)
  view.setUint32(20, config.drop_ppm, true)
  view.setUint32(24, config.dup_ppm, true)
  view.setUint32(28, config.reorder_ppm, true)
  view.setUint32(32, config.reorder_window_us, true)
  view.setUint32(36, config.partition_ppm, true)
  view.setUint32(40, config.partition_asym_ppm, true)
  view.setUint32(44, config.crash_ppm, true)
  view.setUint32(48, config.downtime_max_us, true)
  view.setUint32(52, config.clock_drift_ppm, true)
  view.setUint32(56, config.clock_jump_ppm, true)
  view.setUint32(60, config.clock_jump_max_us, true)
  view.setUint32(64, config.disk_lose_ppm, true)
  view.setUint32(68, config.disk_tear_ppm, true)
  view.setUint32(72, config.rollback_ppm, true)
  view.setUint32(76, config.client_interval_us, true)
  return out
}

export function decodeConfig(input) {
  const bytes = input instanceof Uint8Array
    ? input
    : input instanceof ArrayBuffer
      ? new Uint8Array(input)
      : null
  if (!bytes) {
    throw new ConfigError('Length', 'config input must be a Uint8Array or ArrayBuffer', { got: 0 })
  }
  if (bytes.byteLength !== CONFIG_BYTES) {
    throw new ConfigError('Length', `expected ${CONFIG_BYTES} config bytes, got ${bytes.byteLength}`, {
      got: bytes.byteLength,
    })
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
  return validateConfig({
    version: view.getUint8(0),
    protocol: view.getUint8(1),
    bug: view.getUint8(2),
    nodes: view.getUint8(3),
    max_events: view.getUint32(4, true),
    epoch_us: view.getUint32(8, true),
    latency_min_us: view.getUint32(12, true),
    latency_max_us: view.getUint32(16, true),
    drop_ppm: view.getUint32(20, true),
    dup_ppm: view.getUint32(24, true),
    reorder_ppm: view.getUint32(28, true),
    reorder_window_us: view.getUint32(32, true),
    partition_ppm: view.getUint32(36, true),
    partition_asym_ppm: view.getUint32(40, true),
    crash_ppm: view.getUint32(44, true),
    downtime_max_us: view.getUint32(48, true),
    clock_drift_ppm: view.getUint32(52, true),
    clock_jump_ppm: view.getUint32(56, true),
    clock_jump_max_us: view.getUint32(60, true),
    disk_lose_ppm: view.getUint32(64, true),
    disk_tear_ppm: view.getUint32(68, true),
    rollback_ppm: view.getUint32(72, true),
    client_interval_us: view.getUint32(76, true),
  })
}
