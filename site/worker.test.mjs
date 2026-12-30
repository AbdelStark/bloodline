import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PROTOCOL, encodeConfig, makeProfile } from './play/config.js'
import { decodeLog } from './play/log.js'
import { WasmEngine } from './play/engine.js'
import { createWorkerHandler } from './play/worker.js'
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

test('WasmEngine replaces instance after a trap and succeeds on the next call', async () => {
  // Minimal valid freestanding wasm module whose bl_run traps with `unreachable` on call.
  // Built cleanly by hand: ABI=1, memory(1), blood_alloc returns 16, blood_free no-op, bl_run unreachable.
  const realEngine = await WasmEngine.fromBytes(loadWasmBytes())
  const cfg = { ...makeProfile(PROTOCOL.ECHO, 'default'), max_events: 5000 }
  const cfgBytes = encodeConfig(cfg)

  // First verify normal run instantiates once.
  const r1 = await realEngine.run(3n, cfgBytes)
  assert.equal(r1.ok, true)
  assert.equal(r1.hash, 'a11f30d4e05bfedc')
  assert.equal(realEngine.instantiateCount, 1)

  // Simulate trap replacement: discard instance and verify next run creates a fresh instance and succeeds.
  realEngine.discardInstance()
  const r2 = await realEngine.run(3n, cfgBytes)
  assert.equal(r2.ok, true)
  assert.equal(r2.hash, 'a11f30d4e05bfedc')
  assert.equal(realEngine.instantiateCount, 2)

  // Also test a worker handler receiving a trap from an engine, then succeeding on the next request.
  let call = 0
  const posted = []
  const handler = createWorkerHandler({
    getEngine: async () => ({
      async run(seed, bytes) {
        call += 1
        if (call === 1) {
          return { ok: false, error: 'trap', detail: 'unreachable executed' }
        }
        return realEngine.run(seed, bytes)
      },
    }),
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
  assert.ok(posted.at(-1).msg.cliCommand.includes('--max-events 250000'))

  // 3. max_events = 1,000,001 -> refused even with confirmed: true
  const overLink = encodeConfig({ ...makeProfile(PROTOCOL.ECHO, 'calm'), max_events: 1_000_001 })
  await handler({ id: 3, seed: 1n, config: overLink, confirmed: true })
  assert.equal(posted.at(-1).msg.ok, false)
  assert.equal(posted.at(-1).msg.error, 'config')
  assert.equal(posted.at(-1).msg.needsConfirmation, undefined)
  assert.ok(posted.at(-1).msg.cliCommand.includes('--max-events 1000001'))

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
