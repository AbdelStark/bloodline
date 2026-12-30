import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PROTOCOL, encodeConfig, makeProfile } from './play/config.js'
import { LINK_MAX_EVENTS, SLIDER_MAX_EVENTS, WasmEngine } from './play/engine.js'
import { createWorkerHandler } from './play/worker.js'
import { LinkError, MAX_LINK_LENGTH, encodeChaos, parseShareLink } from './play/url.js'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const wasmPath = join(root, 'site/play/engine/v1/bloodline.wasm')

function xorshift64(state) {
  let x = BigInt.asUintN(64, state)
  x ^= BigInt.asUintN(64, x << 13n)
  x ^= x >> 7n
  x ^= BigInt.asUintN(64, x << 17n)
  return BigInt.asUintN(64, x)
}

test('hostile link corpus: XSS, prototype pollution, control chars, schemes, and oversized URLs are rejected with LinkError', () => {
  const validChaos = encodeChaos(makeProfile(PROTOCOL.RAFT, 'default'))
  const hostileLinks = [
    `?seed=<script>alert(1)</script>&chaos=${validChaos}`,
    `?seed=7&chaos=<script>alert(1)</script>`,
    `?seed=7&chaos=${validChaos}&t=<img src=x onerror=alert(1)>`,
    `?seed=7&chaos=${validChaos}&__proto__=polluted`,
    `?seed=7&chaos=${validChaos}&constructor=1`,
    `?seed=7&chaos=${validChaos}&prototype=1`,
    `?seed=7&chaos=${validChaos}&extra=1`,
    `?seed=7&chaos=${validChaos}&t=1&t=2`,
    `javascript://alert(1)?seed=7&chaos=${validChaos}`,
    `data:text/html,<script>alert(1)</script>`,
    `http://[::1?seed=7&chaos=${validChaos}`,
    `?seed=7\x00&chaos=${validChaos}`,
    `?seed=7\n&chaos=${validChaos}`,
    `?seed=７&chaos=${validChaos}`, // full-width Unicode digit homoglyph
    `?seed=7&chaos=${'A'.repeat(MAX_LINK_LENGTH + 1)}`,
    `?seed=18446744073709551616&chaos=${validChaos}`,
    `?seed=-1&chaos=${validChaos}`,
    `?seed=0x7&chaos=${validChaos}`,
    `?seed=7&chaos=${validChaos.slice(0, 106)}`,
    `?seed=7&chaos=${validChaos}A`,
    `?seed=7&chaos=${validChaos}=`,
  ]

  for (const link of hostileLinks) {
    assert.throws(
      () => parseShareLink(link),
      (err) => err instanceof LinkError,
      `expected LinkError for hostile link: ${JSON.stringify(link.slice(0, 120))}`,
    )
  }
})

test('5,000 deterministic fuzzed query strings always fail cleanly with LinkError (never uncaught)', () => {
  const alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_=&#?%<>"\'\\/\x00\n\t;:'
  let rng = 0x9e3779b97f4a7c15n

  for (let i = 0; i < 5_000; i++) {
    rng = xorshift64(rng)
    const len = Number(rng % 180n)
    let raw = i % 3 === 0 ? '?seed=' : i % 3 === 1 ? '#chaos=' : ''
    for (let j = 0; j < len; j++) {
      rng = xorshift64(rng)
      raw += alphabet[Number(rng % BigInt(alphabet.length))]
    }
    try {
      parseShareLink(raw)
      assert.fail(`unexpectedly accepted fuzzed link #${i}`)
    } catch (err) {
      assert.ok(err instanceof LinkError, `fuzzed link #${i} threw non-LinkError: ${err}`)
    }
  }
})

test('event cap boundaries: 200,000 runs directly; 200,001 requires confirmation; 1,000,000 runs if confirmed; 1,000,001 refused', async () => {
  const runs = []
  const posted = []
  const handler = createWorkerHandler({
    getEngine: async () => ({
      async run(seed, cfgBytes) {
        runs.push({ seed, len: cfgBytes.byteLength })
        return { ok: true, log: new ArrayBuffer(0), hash: '0000000000000000', elapsedMs: 1 }
      },
    }),
    postMessage: (msg) => posted.push(msg),
  })

  const base = makeProfile(PROTOCOL.ECHO, 'calm')

  // 200,000 -> runs directly without confirmation.
  await handler({ id: 1, seed: 1n, config: encodeConfig({ ...base, max_events: SLIDER_MAX_EVENTS }), confirmed: false })
  assert.equal(posted.at(-1).ok, true)
  assert.equal(runs.length, 1)

  // 200,001 without confirmation -> refused with needsConfirmation: true (never auto-runs).
  await handler({ id: 2, seed: 1n, config: encodeConfig({ ...base, max_events: SLIDER_MAX_EVENTS + 1 }), confirmed: false })
  assert.equal(posted.at(-1).ok, false)
  assert.equal(posted.at(-1).needsConfirmation, true)
  assert.equal(runs.length, 1)

  // 1,000,000 with explicit confirmation -> allowed.
  await handler({ id: 3, seed: 1n, config: encodeConfig({ ...base, max_events: LINK_MAX_EVENTS }), confirmed: true })
  assert.equal(posted.at(-1).ok, true)
  assert.equal(runs.length, 2)

  // 1,000,001 even with confirmation -> refused with CLI command.
  await handler({ id: 4, seed: 1n, config: encodeConfig({ ...base, max_events: LINK_MAX_EVENTS + 1 }), confirmed: true })
  assert.equal(posted.at(-1).ok, false)
  assert.equal(posted.at(-1).needsConfirmation, undefined)
  assert.ok(posted.at(-1).cliCommand.startsWith('bloodline replay --chaos '))
  assert.equal(runs.length, 2)
})

test('500 random 80-byte configs passed directly to bloodline.wasm never trap the module', async () => {
  assert.ok(existsSync(wasmPath), `missing ${wasmPath}`)
  const engine = await WasmEngine.fromBytes(readFileSync(wasmPath))
  let rng = 0x517cc1b727220a95n

  for (let i = 0; i < 500; i++) {
    const raw = new Uint8Array(80)
    for (let b = 0; b < 80; b++) {
      rng = xorshift64(rng)
      raw[b] = Number(rng & 0xffn)
    }
    const res = await engine.run(BigInt(i), raw)
    assert.notEqual(res.error, 'trap', `random 80-byte config #${i} trapped bloodline.wasm: ${res.detail}`)
  }
  assert.equal(engine.instantiateCount, 1, 'module instance should never have been discarded due to a trap')
})

test('zero HTML insertion or dynamic code evaluation across all browser scripts (site/play/*.js and site/js/*.mjs)', () => {
  const dirs = [join(root, 'site/play'), join(root, 'site/js')]
  const forbidden = /\.innerHTML\b|\.outerHTML\b|insertAdjacentHTML\b|document\.write\b|\beval\s*\(|\bnew\s+Function\s*\(/
  let checked = 0

  for (const dir of dirs) {
    for (const file of readdirSync(dir)) {
      if (!file.endsWith('.js') && !file.endsWith('.mjs')) continue
      const src = readFileSync(join(dir, file), 'utf8')
      assert.equal(forbidden.test(src), false, `forbidden HTML/eval sink found in ${join(dir, file)}`)
      checked += 1
    }
  }
  assert.ok(checked >= 9, `expected >= 9 browser script files checked, got ${checked}`)
})
