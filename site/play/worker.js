// RFC-0014 Web Worker entry point and testable message handler.
// Zero external dependencies; runs in a browser Module Worker and in Node.js tests.

import { BUG_NAME, PROTOCOL_NAME, decodeConfig } from './config.js'
import { LINK_MAX_EVENTS, SLIDER_MAX_EVENTS, WasmEngine } from './engine.js'
import { formatSeed } from './url.js'

export function buildCliCommand(seed, cfg) {
  const proto = PROTOCOL_NAME[cfg.protocol] ?? 'raft'
  const bug = BUG_NAME[cfg.protocol]?.[cfg.bug] ?? 'none'
  const seedStr = typeof seed === 'bigint' ? formatSeed(seed) : String(seed)
  const bugFlag = bug !== 'none' ? ` --bug ${bug}` : ''
  return `bloodline replay --protocol ${proto} --nodes ${cfg.nodes} --seed ${seedStr} --max-events ${cfg.max_events}${bugFlag}`
}

export function createWorkerHandler({ getEngine, postMessage }) {
  let busy = false
  let pending = null

  async function processRequest(req) {
    const { id, seed, config, confirmed = false, initialBufferBytes } = req
    const configBytes = config instanceof Uint8Array
      ? config
      : config instanceof ArrayBuffer
        ? new Uint8Array(config)
        : null

    let decoded
    try {
      decoded = decodeConfig(configBytes)
    } catch (err) {
      postMessage({ id, ok: false, error: 'config', detail: err instanceof Error ? err.message : String(err) })
      return
    }

    if (decoded.max_events > LINK_MAX_EVENTS) {
      postMessage({
        id,
        ok: false,
        error: 'config',
        detail: `max_events (${decoded.max_events}) exceeds browser limit of ${LINK_MAX_EVENTS}`,
        cliCommand: buildCliCommand(seed, decoded),
      })
      return
    }

    if (decoded.max_events > SLIDER_MAX_EVENTS && !confirmed) {
      postMessage({
        id,
        ok: false,
        error: 'config',
        detail: `max_events (${decoded.max_events}) exceeds ${SLIDER_MAX_EVENTS}; confirmation required`,
        needsConfirmation: true,
        cliCommand: buildCliCommand(seed, decoded),
      })
      return
    }

    let engine
    try {
      engine = await getEngine(decoded.version)
    } catch (err) {
      postMessage({
        id,
        ok: false,
        error: 'trap',
        detail: err instanceof Error ? err.message : String(err),
      })
      return
    }

    const result = await engine.run(seed, configBytes, initialBufferBytes ? { initialBufferBytes } : undefined)
    if (result.ok) {
      postMessage(
        { id, ok: true, log: result.log, hash: result.hash, elapsedMs: result.elapsedMs },
        [result.log],
      )
    } else {
      postMessage({ id, ok: false, error: result.error, detail: result.detail })
    }
  }

  async function drain() {
    if (busy) return
    busy = true
    try {
      while (pending !== null) {
        const next = pending
        pending = null
        await processRequest(next)
      }
    } finally {
      busy = false
    }
  }

  return function onMessage(req) {
    // Latest queued request replaces any older queued request (RFC-0014#worker-protocol).
    pending = req
    return drain()
  }
}

const isWorkerScope =
  typeof self !== 'undefined' &&
  typeof self.postMessage === 'function' &&
  typeof window === 'undefined'

if (isWorkerScope) {
  const engines = new Map()
  const getEngine = async (version) => {
    if (!engines.has(version)) {
      const wasmUrl = new URL(`./engine/v${version}/bloodline.wasm`, import.meta.url)
      const promise = WasmEngine.fromUrl(wasmUrl).catch((err) => {
        engines.delete(version)
        throw err
      })
      engines.set(version, promise)
    }
    return engines.get(version)
  }

  const handler = createWorkerHandler({
    getEngine,
    postMessage: (msg, transfer) => self.postMessage(msg, transfer),
  })
  self.addEventListener('message', (event) => {
    handler(event.data)
  })
}
