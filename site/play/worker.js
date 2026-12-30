// RFC-0014 Web Worker entry point and testable message handler.
// Zero external dependencies; runs in a browser Module Worker and in Node.js tests.

import { ConfigError, decodeConfig } from './config.js'
import { LINK_MAX_EVENTS, SLIDER_MAX_EVENTS, WasmEngine } from './engine.js'
import { encodeChaos, formatSeed } from './url.js'

export function buildCliCommand(seed, cfg) {
  const seedStr = typeof seed === 'bigint' ? formatSeed(seed) : String(seed)
  return `bloodline replay --chaos ${encodeChaos(cfg)} --seed ${seedStr}`
}

export function resolveEngineUrl(manifest, version, baseUrl = import.meta.url) {
  const versions = manifest?.versions ?? {}
  const entry = versions[String(version)]
  if (!entry || typeof entry.path !== 'string') {
    const available = Object.keys(versions).sort((a, b) => Number(a) - Number(b))
    const err = new Error(
      `config version ${version} is not supported by this site (available versions: ${available.join(', ') || 'none'})`,
    )
    err.code = 'UnknownConfigVersion'
    err.version = version
    err.available = available
    throw err
  }
  const manifestBase = new URL('./engine/', baseUrl)
  return new URL(entry.path, manifestBase)
}

export function createVersionedEngineLoader({ loadManifest, loadEngine, baseUrl = import.meta.url }) {
  let manifestPromise = null
  const engines = new Map()

  const getManifest = () => {
    if (!manifestPromise) {
      manifestPromise = Promise.resolve().then(loadManifest).catch((err) => {
        manifestPromise = null
        throw err
      })
    }
    return manifestPromise
  }

  return async function getEngine(version) {
    const key = String(version)
    if (!engines.has(key)) {
      const manifest = await getManifest()
      const wasmUrl = resolveEngineUrl(manifest, version, baseUrl)
      const promise = Promise.resolve()
        .then(() => loadEngine(wasmUrl, version))
        .catch((err) => {
          engines.delete(key)
          throw err
        })
      engines.set(key, promise)
    }
    return engines.get(key)
  }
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
      if (err instanceof ConfigError && err.code === 'Version') {
        postMessage({
          id,
          ok: false,
          error: 'config',
          code: 'UnknownConfigVersion',
          detail: `link uses config version ${err.got}, which needs a newer engine`,
        })
        return
      }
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
      const isUnknownVersion = err?.code === 'UnknownConfigVersion'
      postMessage({
        id,
        ok: false,
        error: isUnknownVersion ? 'config' : 'trap',
        ...(isUnknownVersion ? { code: 'UnknownConfigVersion' } : {}),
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
  const getEngine = createVersionedEngineLoader({
    loadManifest: async () => {
      const res = await fetch(new URL('./engine/manifest.json', import.meta.url))
      if (!res.ok) throw new Error(`failed to fetch engine manifest (${res.status})`)
      return res.json()
    },
    loadEngine: (wasmUrl) => WasmEngine.fromUrl(wasmUrl),
  })

  const handler = createWorkerHandler({
    getEngine,
    postMessage: (msg, transfer) => self.postMessage(msg, transfer),
  })
  self.addEventListener('message', (event) => {
    handler(event.data)
  })
}
