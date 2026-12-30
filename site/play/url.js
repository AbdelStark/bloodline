// RFC-0006 share link codec: strict unpadded base64url (RFC 4648 section 5) and BigInt u64 seeds.
// Zero external dependencies; runs identically in browsers and Node.js.

import { CONFIG_BYTES, decodeConfig, encodeConfig } from './config.js'

export const U64_MAX = 18446744073709551615n
export const CHAOS_B64URL_LENGTH = 107
export const MAX_LINK_LENGTH = 2048
const ALLOWED_PARAMS = new Set(['seed', 'chaos', 't'])

const B64_ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
const B64_DECODE = new Int16Array(128).fill(-1)
for (let i = 0; i < B64_ALPHABET.length; i++) {
  B64_DECODE[B64_ALPHABET.charCodeAt(i)] = i
}

export class LinkError extends Error {
  constructor(code, message, details = {}) {
    super(message)
    this.name = 'LinkError'
    this.code = code
    Object.assign(this, details)
  }
}

export function encodeBase64Url(input) {
  const bytes = input instanceof Uint8Array
    ? input
    : input instanceof ArrayBuffer
      ? new Uint8Array(input)
      : null
  if (!bytes) {
    throw new LinkError('InvalidBase64Url', 'input must be a Uint8Array or ArrayBuffer')
  }
  let out = ''
  let i = 0
  for (; i + 2 < bytes.length; i += 3) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8) | bytes[i + 2]
    out += B64_ALPHABET[(n >>> 18) & 63]
    out += B64_ALPHABET[(n >>> 12) & 63]
    out += B64_ALPHABET[(n >>> 6) & 63]
    out += B64_ALPHABET[n & 63]
  }
  const rem = bytes.length - i
  if (rem === 1) {
    const n = bytes[i]
    out += B64_ALPHABET[(n >>> 2) & 63]
    out += B64_ALPHABET[(n << 4) & 63]
  } else if (rem === 2) {
    const n = (bytes[i] << 8) | bytes[i + 1]
    out += B64_ALPHABET[(n >>> 10) & 63]
    out += B64_ALPHABET[(n >>> 4) & 63]
    out += B64_ALPHABET[(n << 2) & 63]
  }
  return out
}

export function decodeBase64Url(str) {
  if (typeof str !== 'string') {
    throw new LinkError('InvalidBase64Url', 'base64url input must be a string')
  }
  const rem = str.length % 4
  if (rem === 1) {
    throw new LinkError('InvalidBase64Url', `invalid base64url length: ${str.length}`, { got: str.length })
  }
  const vals = new Uint8Array(str.length)
  for (let i = 0; i < str.length; i++) {
    const code = str.charCodeAt(i)
    if (code >= 128 || B64_DECODE[code] < 0) {
      throw new LinkError('InvalidBase64Url', `invalid base64url character at index ${i}`, { index: i })
    }
    vals[i] = B64_DECODE[code]
  }

  const fullGroups = Math.floor(str.length / 4)
  const outLen = fullGroups * 3 + (rem === 2 ? 1 : rem === 3 ? 2 : 0)
  const out = new Uint8Array(outLen)
  let o = 0
  let i = 0
  for (let g = 0; g < fullGroups; g++) {
    const n = (vals[i] << 18) | (vals[i + 1] << 12) | (vals[i + 2] << 6) | vals[i + 3]
    out[o++] = (n >>> 16) & 255
    out[o++] = (n >>> 8) & 255
    out[o++] = n & 255
    i += 4
  }
  if (rem === 2) {
    if ((vals[i + 1] & 0x0f) !== 0) {
      throw new LinkError('NonCanonicalBase64Url', 'non-zero trailing bits in base64url input')
    }
    out[o++] = ((vals[i] << 2) | (vals[i + 1] >>> 4)) & 255
  } else if (rem === 3) {
    if ((vals[i + 2] & 0x03) !== 0) {
      throw new LinkError('NonCanonicalBase64Url', 'non-zero trailing bits in base64url input')
    }
    const n = (vals[i] << 10) | (vals[i + 1] << 4) | (vals[i + 2] >>> 2)
    out[o++] = (n >>> 8) & 255
    out[o++] = n & 255
  }
  return out
}

export function parseSeed(raw) {
  if (typeof raw !== 'string' || raw.length === 0 || !/^[0-9]+$/.test(raw)) {
    throw new LinkError('InvalidSeed', `seed must be a base-10 unsigned 64-bit integer: ${JSON.stringify(raw)}`, {
      value: raw,
    })
  }
  const value = BigInt(raw)
  if (value < 0n || value > U64_MAX) {
    throw new LinkError('InvalidSeed', `seed exceeds u64 range: ${raw}`, { value: raw })
  }
  return value
}

export function formatSeed(seed) {
  if (typeof seed !== 'bigint' || seed < 0n || seed > U64_MAX) {
    throw new LinkError('InvalidSeed', `seed must be a BigInt in [0, 2^64 - 1]`, { value: seed })
  }
  return seed.toString(10)
}

export function encodeChaos(configOrBytes) {
  const bytes = configOrBytes instanceof Uint8Array
    ? (decodeConfig(configOrBytes), configOrBytes)
    : encodeConfig(configOrBytes)
  return encodeBase64Url(bytes)
}

export function peekConfigVersion(chaosOrBytes) {
  if (chaosOrBytes instanceof Uint8Array) {
    if (chaosOrBytes.byteLength < 1) {
      throw new LinkError('InvalidChaosLength', 'config bytes are empty')
    }
    return chaosOrBytes[0]
  }
  if (typeof chaosOrBytes === 'string') {
    if (chaosOrBytes.length !== CHAOS_B64URL_LENGTH) {
      throw new LinkError('InvalidChaosLength', `chaos must be ${CHAOS_B64URL_LENGTH} base64url characters, got ${chaosOrBytes.length}`, {
        got: chaosOrBytes.length,
      })
    }
    const bytes = decodeBase64Url(chaosOrBytes)
    return bytes[0]
  }
  throw new LinkError('MissingChaos', 'chaos parameter is required')
}

export function decodeChaos(raw) {
  if (typeof raw !== 'string') {
    throw new LinkError('MissingChaos', 'chaos parameter is required')
  }
  if (raw.length !== CHAOS_B64URL_LENGTH) {
    throw new LinkError('InvalidChaosLength', `chaos must be ${CHAOS_B64URL_LENGTH} base64url characters, got ${raw.length}`, {
      got: raw.length,
    })
  }
  const bytes = decodeBase64Url(raw)
  if (bytes.byteLength !== CONFIG_BYTES) {
    throw new LinkError('InvalidChaosLength', `expected ${CONFIG_BYTES} config bytes, got ${bytes.byteLength}`, {
      got: bytes.byteLength,
    })
  }
  try {
    const config = decodeConfig(bytes)
    return { config, bytes }
  } catch (err) {
    throw new LinkError('InvalidConfig', `invalid chaos config: ${err.message}`, { cause: err })
  }
}

function extractParams(input) {
  if (input instanceof URLSearchParams) return input
  if (typeof input !== 'string') {
    throw new LinkError('MissingSeed', 'link input must be a string or URLSearchParams')
  }
  if (input.length > MAX_LINK_LENGTH) {
    throw new LinkError('LinkTooLong', `link exceeds maximum length of ${MAX_LINK_LENGTH} characters`, {
      got: input.length,
    })
  }
  if (/[\x00-\x1f\x7f]/.test(input)) {
    throw new LinkError('InvalidControlChar', 'link contains disallowed control characters')
  }
  const trimmed = input.trim()
  if (trimmed.includes('://')) {
    let url
    try {
      url = new URL(trimmed)
    } catch {
      throw new LinkError('InvalidUrl', 'malformed URL')
    }
    if (url.protocol !== 'http:' && url.protocol !== 'https:') {
      throw new LinkError('InvalidUrl', `disallowed URL scheme: ${url.protocol}`)
    }
    if (url.search && url.search.length > 1) return url.searchParams
    if (url.hash && url.hash.length > 1) return new URLSearchParams(url.hash.slice(1))
    return new URLSearchParams()
  }
  if (trimmed.startsWith('?') || trimmed.startsWith('#')) {
    return new URLSearchParams(trimmed.slice(1))
  }
  return new URLSearchParams(trimmed)
}

export function parseShareLink(input) {
  const params = extractParams(input)
  for (const key of params.keys()) {
    if (!ALLOWED_PARAMS.has(key)) {
      throw new LinkError('UnknownParam', `unexpected link parameter: ${JSON.stringify(key)}`, { key })
    }
  }

  const allSeeds = params.getAll('seed')
  if (allSeeds.length === 0) {
    throw new LinkError('MissingSeed', 'missing required seed parameter')
  }
  if (allSeeds.length > 1) {
    throw new LinkError('InvalidSeed', 'duplicate seed parameter')
  }
  const seed = parseSeed(allSeeds[0])

  const allChaos = params.getAll('chaos')
  if (allChaos.length === 0) {
    throw new LinkError('MissingChaos', 'missing required chaos parameter')
  }
  if (allChaos.length > 1) {
    throw new LinkError('InvalidChaosLength', 'duplicate chaos parameter')
  }
  const { config, bytes: configBytes } = decodeChaos(allChaos[0])

  let cursor = null
  const allCursors = params.getAll('t')
  if (allCursors.length > 1) {
    throw new LinkError('InvalidCursor', 'duplicate cursor parameter t')
  }
  if (allCursors.length === 1) {
    const rawCursor = allCursors[0]
    if (!/^[0-9]+$/.test(rawCursor)) {
      throw new LinkError('InvalidCursor', `invalid cursor parameter t: ${JSON.stringify(rawCursor)}`, { value: rawCursor })
    }
    const parsed = Number(rawCursor)
    if (!Number.isSafeInteger(parsed) || parsed < 0) {
      throw new LinkError('InvalidCursor', `cursor out of range: ${rawCursor}`, { value: rawCursor })
    }
    cursor = parsed
  }

  return { seed, config, configBytes, cursor }
}

export function formatShareLink({ seed, config, cursor = null, baseUrl = '' }) {
  const seedStr = formatSeed(typeof seed === 'bigint' ? seed : parseSeed(String(seed)))
  const chaosStr = encodeChaos(config)
  let query = `?seed=${seedStr}&chaos=${chaosStr}`
  if (cursor !== null && cursor !== undefined) {
    if (typeof cursor !== 'number' || !Number.isSafeInteger(cursor) || cursor < 0) {
      throw new LinkError('InvalidCursor', `cursor must be a non-negative safe integer, got ${cursor}`, { value: cursor })
    }
    query += `&t=${cursor}`
  }
  return `${baseUrl}${query}`
}
