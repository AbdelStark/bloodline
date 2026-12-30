import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PROTOCOL, encodeConfig, makeProfile } from './play/config.js'
import { decodeLog } from './play/log.js'
import { WasmEngine } from './play/engine.js'
import { createVersionedEngineLoader, createWorkerHandler, resolveEngineUrl } from './play/worker.js'
import { encodeBase64Url, peekConfigVersion } from './play/url.js'
import { SimulationClient } from './play/client.js'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const wasmPath = join(root, 'site/play/engine/v1/bloodline.wasm')

function loadWasmBytes() {
  assert.ok(
    existsSync(wasmPath),
    `missing ${wasmPath}; run blood build bloodline_wasm --target wasm32-unknown-unknown --emit cdylib -o site/play/engine/v1/bloodline.wasm`,
  )
  return readFileSync(wasmPath)
}

test('WasmEngine runs Raft golden seed 1, handles status-2 exact-size retry, and matches golden.tsv hash', async () => {
  const engine = await WasmEngine.fromBytes(loadWasmBytes())
  const cfg = { ...makeProfile(PROTOCOL.RAFT, 'calm'), max_events: 5000 }
  const cfgBytes = encodeConfig(cfg)

  // Force status-2 retry with a tiny 64-byte initial buffer.
  const res = await engine.run(1n, cfgBytes, { initialBufferBytes: 64 })
  assert.equal(res.ok, true)
  assert.equal(res.retried, true)
  assert.equal(res.hash, '2fa03d5c1b797b01')
  assert.ok(res.log instanceof ArrayBuffer)
  assert.ok(res.elapsedMs >= 0)

  const decoded = decodeLog(res.log)
  assert.equal(decoded.traceHashHex, '2fa03d5c1b797b01')
  assert.equal(decoded.records.length, 12416)
})

// Minimal valid freestanding wasm binary: exports memory(1), bl_abi_version()->1,
// blood_alloc(i32,i32)->16, blood_free(i32,i32)->void, bl_run(i64,i32,i32,i32,i32)->i64 (unreachable).
function makeTrappingWasmBytes() {
  const sec = (id, body) => [id, body.length, ...body]
  const str = (s) => [s.length, ...[...s].map((c) => c.charCodeAt(0))]
  const typeSec = sec(1, [
    4, // 4 function types
    0x60, 0, 1, 0x7f, // 0: () -> i32
    0x60, 2, 0x7f, 0x7f, 1, 0x7f, // 1: (i32, i32) -> i32
    0x60, 2, 0x7f, 0x7f, 0, // 2: (i32, i32) -> ()
    0x60, 5, 0x7e, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7e, // 3: (i64, i32, i32, i32, i32) -> i64
  ])
  const funcSec = sec(3, [4, 0, 1, 2, 3])
  const memSec = sec(5, [1, 0, 1]) // 1 page min
  const expSec = sec(7, [
    5,
    ...str('memory'), 2, 0,
    ...str('bl_abi_version'), 0, 0,
    ...str('blood_alloc'), 0, 1,
    ...str('blood_free'), 0, 2,
    ...str('bl_run'), 0, 3,
  ])
  const body = (code) => [code.length + 2, 0, ...code, 0x0b]
  const codeSec = sec(10, [
    4,
    ...body([0x41, 0x01]), // i32.const 1
    ...body([0x41, 0x10]), // i32.const 16
    ...body([]), // nop
    ...body([0x00]), // unreachable
  ])
  return new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...typeSec, ...funcSec, ...memSec, ...expSec, ...codeSec])
}

test('WasmEngine catches traps, discards and replaces the trapped instance, and worker recovers cleanly', async () => {
  const cfg = { ...makeProfile(PROTOCOL.ECHO, 'default'), max_events: 5000 }
  const cfgBytes = encodeConfig(cfg)

  // 1. Exercise WasmEngine.run's real WebAssembly.RuntimeError trap catch + instance discard.
  const trapEngine = await WasmEngine.fromBytes(makeTrappingWasmBytes())
  const t1 = await trapEngine.run(1n, cfgBytes)
  assert.equal(t1.ok, false)
  assert.equal(t1.error, 'trap')
  assert.equal(trapEngine.instantiateCount, 1)

  // Next call must instantiate a fresh replacement instance (count rises to 2).
  const t2 = await trapEngine.run(1n, cfgBytes)
  assert.equal(t2.ok, false)
  assert.equal(t2.error, 'trap')
  assert.equal(trapEngine.instantiateCount, 2)

  // 2. Real bloodline.wasm succeeds before and after instance replacement.
  const realEngine = await WasmEngine.fromBytes(loadWasmBytes())
  const r1 = await realEngine.run(3n, cfgBytes)
  assert.equal(r1.ok, true)
  assert.equal(r1.hash, 'a11f30d4e05bfedc')
  assert.equal(realEngine.instantiateCount, 1)

  realEngine.discardInstance()
  const r2 = await realEngine.run(3n, cfgBytes)
  assert.equal(r2.ok, true)
  assert.equal(r2.hash, 'a11f30d4e05bfedc')
  assert.equal(realEngine.instantiateCount, 2)

  // 3. Worker handler returns ok: false on trap, then ok: true with transferable ArrayBuffer on next request.
  let call = 0
  const posted = []
  const handler = createWorkerHandler({
    getEngine: async () => {
      call += 1
      return call === 1 ? trapEngine : realEngine
    },
    postMessage: (msg, transfer) => posted.push({ msg, transfer }),
  })

  await handler({ id: 1, seed: 3n, config: cfgBytes })
  await handler({ id: 2, seed: 3n, config: cfgBytes })

  assert.equal(posted.length, 2)
  assert.equal(posted[0].msg.ok, false)
  assert.equal(posted[0].msg.error, 'trap')
  assert.equal(posted[1].msg.ok, true)
  assert.equal(posted[1].msg.hash, 'a11f30d4e05bfedc')
  assert.deepEqual(posted[1].transfer, [posted[1].msg.log])
})

test('worker handler returns ok: false for config, memory, trap, and enforces max_events caps', async () => {
  const realEngine = await WasmEngine.fromBytes(loadWasmBytes())
  const posted = []
  let injectMemoryError = false

  const handler = createWorkerHandler({
    getEngine: async () => ({
      async run(seed, bytes) {
        if (injectMemoryError) {
          return { ok: false, error: 'memory', detail: 'wasm allocator returned null' }
        }
        return realEngine.run(seed, bytes)
      },
    }),
    postMessage: (msg, transfer) => posted.push({ msg, transfer }),
  })

  // 1. Malformed config bytes -> error: "config"
  await handler({ id: 1, seed: 1n, config: new Uint8Array(10) })
  assert.equal(posted.at(-1).msg.ok, false)
  assert.equal(posted.at(-1).msg.error, 'config')

  // 2. max_events = 250,000 without confirmation -> needsConfirmation: true
  const overSlider = encodeConfig({ ...makeProfile(PROTOCOL.ECHO, 'calm'), max_events: 250_000 })
  await handler({ id: 2, seed: 1n, config: overSlider, confirmed: false })
  assert.equal(posted.at(-1).msg.ok, false)
  assert.equal(posted.at(-1).msg.error, 'config')
  assert.equal(posted.at(-1).msg.needsConfirmation, true)
  assert.ok(posted.at(-1).msg.cliCommand.startsWith('bloodline replay --chaos '))
  assert.ok(posted.at(-1).msg.cliCommand.endsWith(' --seed 1'))

  // 3. max_events = 1,000,001 -> refused even with confirmed: true
  const overLink = encodeConfig({ ...makeProfile(PROTOCOL.ECHO, 'calm'), max_events: 1_000_001 })
  await handler({ id: 3, seed: 1n, config: overLink, confirmed: true })
  assert.equal(posted.at(-1).msg.ok, false)
  assert.equal(posted.at(-1).msg.error, 'config')
  assert.equal(posted.at(-1).msg.needsConfirmation, undefined)
  assert.ok(posted.at(-1).msg.cliCommand.startsWith('bloodline replay --chaos '))
  assert.ok(posted.at(-1).msg.cliCommand.endsWith(' --seed 1'))

  // 4. Memory error -> error: "memory"
  injectMemoryError = true
  const validCfg = encodeConfig({ ...makeProfile(PROTOCOL.ECHO, 'calm'), max_events: 100 })
  await handler({ id: 4, seed: 1n, config: validCfg })
  assert.equal(posted.at(-1).msg.ok, false)
  assert.equal(posted.at(-1).msg.error, 'memory')
})

test('SimulationClient terminates and replaces a hung worker on timeout, then serves the next request', async () => {
  let workerIndex = 0
  let terminated = 0
  const client = new SimulationClient({
    timeoutMs: 40,
    workerFactory: () => {
      const idx = ++workerIndex
      return {
        onmessage: null,
        onerror: null,
        postMessage(req) {
          if (idx === 1) {
            // Hang forever on first worker to trigger timeout.
            return
          }
          queueMicrotask(() => {
            this.onmessage?.({
              data: { id: req.id, ok: true, log: new ArrayBuffer(0), hash: '0000000000000000', elapsedMs: 1 },
            })
          })
        },
        terminate() {
          terminated += 1
        },
      }
    },
  })

  try {
    const cfg = encodeConfig(makeProfile(PROTOCOL.ECHO, 'calm'))
    const timedOut = await client.run({ seed: 1n, config: cfg })
    assert.equal(timedOut.ok, false)
    assert.equal(timedOut.error, 'timeout')
    assert.equal(terminated, 1)
    assert.equal(client.restartCount, 1)

    // Subsequent call spins up replacement worker #2 and succeeds.
    const ok = await client.run({ seed: 2n, config: cfg })
    assert.equal(ok.ok, true)
    assert.equal(workerIndex, 2)
  } finally {
    client.dispose()
  }
})

test('versioned engine manifest dispatches v1 and v2 independently and rejects unknown versions cleanly', async () => {
  const manifest = {
    schema: 'bloodline.engine-manifest/1',
    versions: {
      1: { path: './v1/bloodline.wasm', bytes: 100, sha256: 'aaa' },
      2: { path: './v2/bloodline.wasm', bytes: 200, sha256: 'bbb' },
    },
  }
  const baseUrl = 'https://abdelstark.github.io/bloodline/play/worker.js'
  assert.equal(resolveEngineUrl(manifest, 1, baseUrl).href, 'https://abdelstark.github.io/bloodline/play/engine/v1/bloodline.wasm')
  assert.equal(resolveEngineUrl(manifest, 2, baseUrl).href, 'https://abdelstark.github.io/bloodline/play/engine/v2/bloodline.wasm')
  assert.throws(
    () => resolveEngineUrl(manifest, 99, baseUrl),
    (err) => err.code === 'UnknownConfigVersion' && err.message.includes('99'),
  )

  const loadedUrls = []
  const getEngine = createVersionedEngineLoader({
    loadManifest: async () => manifest,
    loadEngine: async (url, ver) => {
      loadedUrls.push(url.href)
      return { version: ver, url: url.href }
    },
    baseUrl,
  })

  const e1 = await getEngine(1)
  const e2 = await getEngine(2)
  const e1Again = await getEngine(1)
  assert.equal(e1.version, 1)
  assert.equal(e2.version, 2)
  assert.equal(e1Again, e1)
  assert.deepEqual(loadedUrls, [
    'https://abdelstark.github.io/bloodline/play/engine/v1/bloodline.wasm',
    'https://abdelstark.github.io/bloodline/play/engine/v2/bloodline.wasm',
  ])

  await assert.rejects(() => getEngine(99), (err) => err.code === 'UnknownConfigVersion')

  // Unknown version config bytes sent to worker return structured UnknownConfigVersion error.
  const posted = []
  const handler = createWorkerHandler({
    getEngine,
    postMessage: (msg) => posted.push(msg),
  })
  const v99Bytes = encodeConfig(makeProfile(PROTOCOL.ECHO, 'calm'))
  v99Bytes[0] = 99
  assert.equal(peekConfigVersion(encodeBase64Url(v99Bytes)), 99)

  await handler({ id: 1, seed: 1n, config: v99Bytes })
  assert.equal(posted.length, 1)
  assert.equal(posted[0].ok, false)
  assert.equal(posted[0].error, 'config')
  assert.equal(posted[0].code, 'UnknownConfigVersion')
  assert.ok(posted[0].detail.includes('99'))
})
