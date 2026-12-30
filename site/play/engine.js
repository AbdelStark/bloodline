// Freestanding bloodline.wasm runner (RFC-0014#module-interface).
// Zero external dependencies; runs in both browser Web Workers and Node.js.

import { CONFIG_BYTES } from './config.js'
import { fnv1a64Hex } from './log.js'
import { U64_MAX } from './url.js'

export const EXPECTED_ABI_VERSION = 1
export const DEFAULT_INITIAL_BUFFER_BYTES = 4 * 1024 * 1024
export const SLIDER_MAX_EVENTS = 200_000
export const LINK_MAX_EVENTS = 1_000_000

function unpackStatus(packed) {
  return Number(BigInt.asUintN(64, packed) >> 32n)
}

function unpackLen(packed) {
  return Number(BigInt.asUintN(64, packed) & 0xffffffffn)
}

export class WasmEngine {
  #module
  #instance = null
  #initialBufferBytes
  #instantiateCount = 0

  constructor(wasmModule, { initialBufferBytes = DEFAULT_INITIAL_BUFFER_BYTES } = {}) {
    if (!(wasmModule instanceof WebAssembly.Module)) {
      throw new TypeError('wasmModule must be a WebAssembly.Module')
    }
    const imports = WebAssembly.Module.imports(wasmModule)
    if (imports.length !== 0) {
      throw new Error(`expected freestanding wasm module with 0 imports, got ${imports.length}`)
    }
    this.#module = wasmModule
    this.#initialBufferBytes = initialBufferBytes
  }

  static async fromBytes(wasmBytes, opts = {}) {
    const mod = await WebAssembly.compile(wasmBytes)
    return new WasmEngine(mod, opts)
  }

  static async fromUrl(url, opts = {}) {
    const response = await fetch(url)
    if (!response.ok) {
      throw new Error(`failed to fetch wasm module (${response.status}): ${url}`)
    }
    const bytes = await response.arrayBuffer()
    return WasmEngine.fromBytes(bytes, opts)
  }

  get instantiateCount() {
    return this.#instantiateCount
  }

  discardInstance() {
    this.#instance = null
  }

  async #ensureInstance() {
    if (this.#instance) return this.#instance
    const instance = await WebAssembly.instantiate(this.#module, {})
    instance.exports.__wasm_call_ctors?.()
    const abi = instance.exports.bl_abi_version()
    if (abi !== EXPECTED_ABI_VERSION) {
      throw new Error(`unsupported wasm ABI version: expected ${EXPECTED_ABI_VERSION}, got ${abi}`)
    }
    this.#instance = instance
    this.#instantiateCount += 1
    return instance
  }

  async run(seed, configBytes, { initialBufferBytes = this.#initialBufferBytes } = {}) {
    if (typeof seed !== 'bigint' || seed < 0n || seed > U64_MAX) {
      return { ok: false, error: 'config', detail: 'seed must be a BigInt in [0, 2^64 - 1]' }
    }
    const cfg = configBytes instanceof Uint8Array
      ? configBytes
      : configBytes instanceof ArrayBuffer
        ? new Uint8Array(configBytes)
        : null
    if (!cfg || cfg.byteLength !== CONFIG_BYTES) {
      return { ok: false, error: 'config', detail: `config must be ${CONFIG_BYTES} bytes` }
    }

    const start = performance.now()
    let instance
    try {
      instance = await this.#ensureInstance()
    } catch (err) {
      this.discardInstance()
      return { ok: false, error: 'trap', detail: err instanceof Error ? err.message : String(err) }
    }

    const { exports } = instance
    let cfgPtr = 0
    let outPtr = 0
    let outLen = Math.max(1, initialBufferBytes)
    let trapped = false
    let retried = false

    try {
      cfgPtr = exports.blood_alloc(CONFIG_BYTES, 16) >>> 0
      if (cfgPtr === 0) {
        this.discardInstance()
        return { ok: false, error: 'memory', detail: 'wasm allocator returned null for config buffer' }
      }
      new Uint8Array(exports.memory.buffer, cfgPtr, CONFIG_BYTES).set(cfg)

      outPtr = exports.blood_alloc(outLen, 16) >>> 0
      if (outPtr === 0) {
        this.discardInstance()
        return { ok: false, error: 'memory', detail: `wasm allocator returned null for ${outLen}-byte output buffer` }
      }

      let packed = exports.bl_run(seed, cfgPtr, CONFIG_BYTES, outPtr, outLen)
      let status = unpackStatus(packed)
      let len = unpackLen(packed)

      if (status === 2) {
        exports.blood_free(outPtr, outLen)
        outPtr = 0
        outLen = len
        retried = true
        outPtr = exports.blood_alloc(outLen, 16) >>> 0
        if (outPtr === 0) {
          this.discardInstance()
          return {
            ok: false,
            error: 'memory',
            detail: `wasm allocator could not grow output buffer to ${outLen} bytes; lower max_events`,
          }
        }
        packed = exports.bl_run(seed, cfgPtr, CONFIG_BYTES, outPtr, outLen)
        status = unpackStatus(packed)
        len = unpackLen(packed)
      }

      if (status === 1) {
        return { ok: false, error: 'config', detail: `invalid config at byte offset ${len}` }
      }
      if (status !== 0) {
        return { ok: false, error: 'memory', detail: `unexpected bl_run status ${status} (len=${len})` }
      }

      // Copy out of linear memory into a standalone transferable ArrayBuffer.
      const logCopy = new Uint8Array(len)
      logCopy.set(new Uint8Array(exports.memory.buffer, outPtr, len))
      const hash = fnv1a64Hex(logCopy)
      const elapsedMs = performance.now() - start
      return { ok: true, log: logCopy.buffer, hash, elapsedMs, retried }
    } catch (err) {
      trapped = true
      this.discardInstance()
      const isMemory = err instanceof RangeError || /memory|oom|out of memory/i.test(String(err))
      return {
        ok: false,
        error: isMemory ? 'memory' : 'trap',
        detail: err instanceof Error ? err.message : String(err),
      }
    } finally {
      if (!trapped) {
        if (outPtr !== 0) exports.blood_free(outPtr, outLen)
        if (cfgPtr !== 0) exports.blood_free(cfgPtr, CONFIG_BYTES)
      }
    }
  }
}
