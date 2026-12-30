import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  CONFIG_BYTES,
  ConfigError,
  PROTOCOL,
  decodeConfig,
  encodeConfig,
  makeProfile,
  validateConfig,
} from './play/config.js'
import {
  LOG_HEADER_BYTES,
  LogError,
  decodeLog,
  fnv1a64,
  fnv1a64Hex,
  formatLogTsv,
  formatRecordOneLine,
} from './play/log.js'
import {
  CHAOS_B64URL_LENGTH,
  LinkError,
  U64_MAX,
  decodeBase64Url,
  decodeChaos,
  encodeBase64Url,
  encodeChaos,
  formatSeed,
  formatShareLink,
  parseSeed,
  parseShareLink,
} from './play/url.js'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const fixtures = join(root, 'conformance/fixtures')

function hexToBytes(hex) {
  const clean = hex.trim()
  const out = new Uint8Array(clean.length / 2)
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16)
  }
  return out
}

function bytesToHex(bytes) {
  return [...bytes].map((b) => b.toString(16).padStart(2, '0')).join('')
}

test('config fixture: default Raft matches conformance/fixtures/config_default_raft.{hex,b64url}', () => {
  const expectedHex = readFileSync(join(fixtures, 'config_default_raft.hex'), 'utf8').trim()
  const expectedB64 = readFileSync(join(fixtures, 'config_default_raft.b64url'), 'utf8').trim()
  assert.equal(expectedB64.length, CHAOS_B64URL_LENGTH)

  const cfg = makeProfile(PROTOCOL.RAFT, 'default')
  const encoded = encodeConfig(cfg)
  assert.equal(encoded.byteLength, CONFIG_BYTES)
  assert.equal(bytesToHex(encoded), expectedHex)
  assert.equal(encodeChaos(cfg), expectedB64)

  const decodedFromHex = decodeConfig(hexToBytes(expectedHex))
  assert.deepEqual(decodedFromHex, cfg)

  const { config: decodedFromB64, bytes } = decodeChaos(expectedB64)
  assert.deepEqual(decodedFromB64, cfg)
  assert.deepEqual(bytes, encoded)
})

test('config validation rejects every ConfigError variant and field bound violation', () => {
  const valid = makeProfile('raft', 'default')

  assert.throws(() => decodeConfig(new Uint8Array(79)), (err) => err instanceof ConfigError && err.code === 'Length')
  assert.throws(() => decodeConfig(new Uint8Array(81)), (err) => err instanceof ConfigError && err.code === 'Length')
  assert.throws(() => validateConfig({ ...valid, version: 2 }), (err) => err instanceof ConfigError && err.code === 'Version')
  assert.throws(() => validateConfig({ ...valid, protocol: 4 }), (err) => err instanceof ConfigError && err.code === 'UnknownProtocol')
  assert.throws(() => validateConfig({ ...valid, protocol: 1, bug: 3 }), (err) => err instanceof ConfigError && err.code === 'UnknownBug')
  assert.throws(() => validateConfig({ ...valid, protocol: 2, bug: 2 }), (err) => err instanceof ConfigError && err.code === 'UnknownBug')
  assert.throws(() => validateConfig({ ...valid, protocol: 3, bug: 1 }), (err) => err instanceof ConfigError && err.code === 'UnknownBug')

  // Raft nodes must be 3 or 5; Vein/Echo 1..8
  assert.throws(() => validateConfig({ ...valid, protocol: 1, nodes: 4 }), (err) => err instanceof ConfigError && err.code === 'OutOfRange' && err.offset === 3)
  assert.doesNotThrow(() => validateConfig({ ...valid, protocol: 1, nodes: 5 }))
  assert.doesNotThrow(() => validateConfig({ ...makeProfile('vein', 'storm'), nodes: 8 }))
  assert.throws(() => validateConfig({ ...makeProfile('vein', 'storm'), nodes: 0 }), (err) => err instanceof ConfigError && err.offset === 3)

  // Latency ordering, rollback on Raft, client_interval_us
  assert.throws(() => validateConfig({ ...valid, latency_min_us: 20_000, latency_max_us: 10_000 }), (err) => err instanceof ConfigError && err.offset === 16)
  assert.throws(() => validateConfig({ ...valid, protocol: 1, rollback_ppm: 1 }), (err) => err instanceof ConfigError && err.offset === 72)
  assert.doesNotThrow(() => validateConfig({ ...makeProfile('vein', 'default'), rollback_ppm: 500_000 }))
  assert.doesNotThrow(() => validateConfig({ ...valid, client_interval_us: 0 }))
  assert.throws(() => validateConfig({ ...valid, client_interval_us: 99 }), (err) => err instanceof ConfigError && err.offset === 76)
  assert.throws(() => validateConfig({ ...valid, clock_drift_ppm: 100_001 }), (err) => err instanceof ConfigError && err.offset === 52)
})

test('event log fixture: log_all_kinds.bin decodes identically to log_all_kinds.tsv with exact FNV-1a trace hash', () => {
  assert.equal(fnv1a64('123456789'), 492395637191921148n)

  const bin = readFileSync(join(fixtures, 'log_all_kinds.bin'))
  const expectedTsv = readFileSync(join(fixtures, 'log_all_kinds.tsv'), 'utf8')
  const decoded = decodeLog(new Uint8Array(bin.buffer, bin.byteOffset, bin.byteLength))

  assert.equal(decoded.traceHashHex, '7b06c387cc2b4402')
  assert.equal(fnv1a64Hex(new Uint8Array(bin.buffer, bin.byteOffset, bin.byteLength)), '7b06c387cc2b4402')
  assert.equal(decoded.header.seed, 42n)
  assert.equal(decoded.header.flags, 0)
  assert.equal(decoded.records.length, 16)
  assert.equal(formatLogTsv(decoded), expectedTsv)
  assert.ok(formatRecordOneLine(decoded.records[3]).includes('Send n0 -> n1'))
})

test('event log decoder rejects truncated, bad-magic, bad-version, bad-flags, unknown-kind, and non-End logs', () => {
  const bin = new Uint8Array(readFileSync(join(fixtures, 'log_all_kinds.bin')))

  assert.throws(() => decodeLog(bin.subarray(0, LOG_HEADER_BYTES - 1)), (err) => err instanceof LogError && err.code === 'Length')
  assert.throws(() => decodeLog(bin.subarray(0, bin.byteLength - 1)), (err) => err instanceof LogError && err.code === 'Length')

  const badMagic = bin.slice()
  badMagic[0] = 0x58
  assert.throws(() => decodeLog(badMagic), (err) => err instanceof LogError && err.code === 'Magic')

  const badVersion = bin.slice()
  badVersion[4] = 2
  assert.throws(() => decodeLog(badVersion), (err) => err instanceof LogError && err.code === 'Version')

  const badFlags = bin.slice()
  badFlags[6] = 2
  assert.throws(() => decodeLog(badFlags), (err) => err instanceof LogError && err.code === 'Flags')

  const badKind = bin.slice()
  badKind[LOG_HEADER_BYTES + 8] = 99
  assert.throws(() => decodeLog(badKind), (err) => err instanceof LogError && err.code === 'UnknownKind' && err.index === 0)

  const noEnd = bin.subarray(0, bin.byteLength - 32)
  assert.throws(() => decodeLog(noEnd), (err) => err instanceof LogError && err.code === 'MissingEnd')

  const trailingAfterEnd = new Uint8Array(bin.byteLength + 32)
  trailingAfterEnd.set(bin, 0)
  trailingAfterEnd.set(bin.subarray(bin.byteLength - 32), bin.byteLength)
  assert.throws(() => decodeLog(trailingAfterEnd), (err) => err instanceof LogError && err.code === 'TrailingAfterEnd')
})

test('seed parser accepts 0 and 2^64 - 1 and rejects 2^64, negative, hex, whitespace, and empty', () => {
  assert.equal(parseSeed('0'), 0n)
  assert.equal(parseSeed('18446744073709551615'), U64_MAX)
  assert.equal(formatSeed(0n), '0')
  assert.equal(formatSeed(U64_MAX), '18446744073709551615')

  for (const bad of ['18446744073709551616', '-1', '0x10', '', ' 42', '42 ', '+7', '1e5', 'abc']) {
    assert.throws(() => parseSeed(bad), (err) => err instanceof LinkError && err.code === 'InvalidSeed', `expected rejection for ${JSON.stringify(bad)}`)
  }
})

test('share links round-trip and strictly reject bad chaos length, padding, and non-canonical trailing bits', () => {
  const expectedB64 = readFileSync(join(fixtures, 'config_default_raft.b64url'), 'utf8').trim()
  const cfg = makeProfile('raft', 'default')

  const url = formatShareLink({
    seed: U64_MAX,
    config: cfg,
    cursor: 42,
    baseUrl: 'https://abdelstark.github.io/bloodline/play/',
  })
  assert.equal(url, `https://abdelstark.github.io/bloodline/play/?seed=18446744073709551615&chaos=${expectedB64}&t=42`)

  const parsed = parseShareLink(url)
  assert.equal(parsed.seed, U64_MAX)
  assert.deepEqual(parsed.config, cfg)
  assert.equal(parsed.cursor, 42)

  // Also works with hash fragment links
  const fromHash = parseShareLink(`#seed=0&chaos=${expectedB64}`)
  assert.equal(fromHash.seed, 0n)
  assert.deepEqual(fromHash.config, cfg)
  assert.equal(fromHash.cursor, null)

  // 106-char and 108-char chaos values rejected
  assert.throws(
    () => parseShareLink(`?seed=7&chaos=${expectedB64.slice(0, 106)}`),
    (err) => err instanceof LinkError && err.code === 'InvalidChaosLength',
  )
  assert.throws(
    () => parseShareLink(`?seed=7&chaos=${expectedB64}A`),
    (err) => err instanceof LinkError && err.code === 'InvalidChaosLength',
  )
  // Padded '=' rejected
  assert.throws(
    () => parseShareLink(`?seed=7&chaos=${expectedB64}=`),
    (err) => err instanceof LinkError && err.code === 'InvalidChaosLength',
  )
  assert.throws(
    () => decodeBase64Url(`${expectedB64}=`),
    (err) => err instanceof LinkError && err.code === 'InvalidBase64Url',
  )

  // Non-canonical trailing bits: last char of expectedB64 is 'A' (0b000000); 'B' (0b000001) sets a pad bit!
  const nonCanonical = `${expectedB64.slice(0, 106)}B`
  assert.equal(nonCanonical.length, 107)
  assert.throws(
    () => decodeChaos(nonCanonical),
    (err) => err instanceof LinkError && err.code === 'NonCanonicalBase64Url',
  )

  // Duplicate seed or chaos parameters rejected
  assert.throws(
    () => parseShareLink(`?seed=1&seed=2&chaos=${expectedB64}`),
    (err) => err instanceof LinkError && err.code === 'InvalidSeed',
  )
  assert.throws(
    () => parseShareLink(`?seed=1&chaos=${expectedB64}&chaos=${expectedB64}`),
    (err) => err instanceof LinkError && err.code === 'InvalidChaosLength',
  )

  // Invalid config payload inside valid 107-char base64url rejected with LinkError('InvalidConfig')
  const badBytes = encodeConfig(cfg)
  badBytes[0] = 99 // invalid version
  const badChaos = encodeBase64Url(badBytes)
  assert.equal(badChaos.length, 107)
  assert.throws(
    () => parseShareLink(`?seed=7&chaos=${badChaos}`),
    (err) => err instanceof LinkError && err.code === 'InvalidConfig' && err.cause instanceof ConfigError && err.cause.code === 'Version',
  )
})
