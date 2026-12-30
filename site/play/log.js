// RFC-0006 binary event log decoder, FNV-1a 64-bit trace hash, and text formatters.
// Zero external dependencies; runs identically in browsers and Node.js.

import { CONFIG_BYTES, decodeConfig } from './config.js'

export const LOG_HEADER_BYTES = 96
export const LOG_RECORD_BYTES = 32
export const LOG_VERSION = 1
export const NO_NODE = 255

const FNV1A_OFFSET_BASIS = 14695981039346656037n
const FNV1A_PRIME = 1099511628211n

export const RECORD_KIND = Object.freeze({
  Epoch: 1,
  Boot: 2,
  Crash: 3,
  Send: 4,
  Blocked: 5,
  Deliver: 6,
  Discard: 7,
  Timer: 8,
  Request: 9,
  Write: 10,
  Fsync: 11,
  Fault: 12,
  Observe: 13,
  Violation: 14,
  DiskImage: 15,
  End: 16,
})

export const RECORD_KIND_NAME = Object.freeze({
  1: 'Epoch',
  2: 'Boot',
  3: 'Crash',
  4: 'Send',
  5: 'Blocked',
  6: 'Deliver',
  7: 'Discard',
  8: 'Timer',
  9: 'Request',
  10: 'Write',
  11: 'Fsync',
  12: 'Fault',
  13: 'Observe',
  14: 'Violation',
  15: 'DiskImage',
  16: 'End',
})

export const END_REASON_NAME = Object.freeze({
  0: 'Budget',
  1: 'Violation',
  2: 'Quiescent',
})

export class LogError extends Error {
  constructor(code, message, details = {}) {
    super(message)
    this.name = 'LogError'
    this.code = code
    Object.assign(this, details)
  }
}

export function fnv1a64(input) {
  const bytes = input instanceof Uint8Array
    ? input
    : input instanceof ArrayBuffer
      ? new Uint8Array(input)
      : new TextEncoder().encode(String(input))
  let hash = FNV1A_OFFSET_BASIS
  for (let i = 0; i < bytes.length; i++) {
    hash = BigInt.asUintN(64, (hash ^ BigInt(bytes[i])) * FNV1A_PRIME)
  }
  return hash
}

export function fnv1a64Hex(input) {
  return fnv1a64(input).toString(16).padStart(16, '0')
}

export function decodeLog(input) {
  const bytes = input instanceof Uint8Array
    ? input
    : input instanceof ArrayBuffer
      ? new Uint8Array(input)
      : null
  if (!bytes) {
    throw new LogError('Length', 'log input must be a Uint8Array or ArrayBuffer', { got: 0 })
  }
  if (bytes.byteLength < LOG_HEADER_BYTES || (bytes.byteLength - LOG_HEADER_BYTES) % LOG_RECORD_BYTES !== 0) {
    throw new LogError('Length', `invalid log length: ${bytes.byteLength}`, { got: bytes.byteLength })
  }
  if (bytes[0] !== 0x42 || bytes[1] !== 0x4c || bytes[2] !== 0x44 || bytes[3] !== 0x4c) {
    throw new LogError('Magic', 'invalid log magic (expected BLDL)')
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
  const version = view.getUint16(4, true)
  if (version !== LOG_VERSION) {
    throw new LogError('Version', `unsupported log version: ${version}`, { got: version })
  }
  const flags = view.getUint16(6, true)
  if ((flags & ~1) !== 0) {
    throw new LogError('Flags', `unknown log header flags: ${flags}`, { got: flags })
  }
  const seed = view.getBigUint64(8, true)

  let config
  try {
    config = decodeConfig(bytes.subarray(16, 16 + CONFIG_BYTES))
  } catch (err) {
    throw new LogError('Config', `invalid config in log header: ${err.message}`, { cause: err })
  }

  const recordCount = (bytes.byteLength - LOG_HEADER_BYTES) / LOG_RECORD_BYTES
  const records = new Array(recordCount)
  for (let index = 0; index < recordCount; index++) {
    const off = LOG_HEADER_BYTES + index * LOG_RECORD_BYTES
    const kind = view.getUint8(off + 8)
    const kindName = RECORD_KIND_NAME[kind]
    if (!kindName) {
      throw new LogError('UnknownKind', `unknown record kind ${kind} at event index ${index}`, { index, kind })
    }
    if (kind === RECORD_KIND.End && index !== recordCount - 1) {
      throw new LogError('TrailingAfterEnd', `End record at event index ${index} before end of log`, { index })
    }
    records[index] = {
      index,
      time_us: view.getBigUint64(off, true),
      kind,
      kindName,
      node: view.getUint8(off + 9),
      peer: view.getUint8(off + 10),
      tag: view.getUint8(off + 11),
      aux: view.getUint32(off + 12, true),
      a: view.getBigUint64(off + 16, true),
      b: view.getBigUint64(off + 24, true),
    }
  }

  if (records.length === 0 || records[records.length - 1].kind !== RECORD_KIND.End) {
    throw new LogError('MissingEnd', 'log does not end with an End record')
  }

  const traceHash = fnv1a64(bytes)
  const traceHashHex = traceHash.toString(16).padStart(16, '0')
  return {
    header: { version, flags, seed, config },
    records,
    traceHash,
    traceHashHex,
  }
}

export function formatRecordTsv(record) {
  return [
    record.index,
    record.time_us.toString(10),
    record.kindName,
    record.node,
    record.peer,
    record.tag,
    record.aux,
    record.a.toString(10),
    record.b.toString(10),
  ].join('\t')
}

export function formatLogTsv(decoded) {
  const lines = [
    `# trace_hash=${decoded.traceHashHex} seed=${decoded.header.seed.toString(10)} flags=${decoded.header.flags}`,
    'index\ttime_us\tkind\tnode\tpeer\ttag\taux\ta\tb',
  ]
  for (const record of decoded.records) {
    lines.push(formatRecordTsv(record))
  }
  return `${lines.join('\n')}\n`
}

export function formatRecordOneLine(record) {
  const nodeLabel = record.node === NO_NODE ? '-' : `n${record.node}`
  const peerLabel = record.peer === NO_NODE ? '' : ` -> n${record.peer}`
  return `#${record.index} t=${record.time_us.toString(10)}us ${record.kindName} ${nodeLabel}${peerLabel} tag=${record.tag} aux=${record.aux} a=${record.a.toString(10)} b=${record.b.toString(10)}`
}
