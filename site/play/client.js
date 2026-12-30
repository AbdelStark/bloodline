// Main-thread Web Worker supervisor with request replacement and 10-second timeout (RFC-0014).
// Zero external dependencies; accepts an injectable workerFactory for Node.js unit tests.

export const DEFAULT_TIMEOUT_MS = 10_000

export class SimulationClient {
  #workerFactory
  #timeoutMs
  #worker = null
  #nextId = 1
  #active = null
  #restarts = 0

  constructor({
    workerFactory = () => new Worker(new URL('./worker.js', import.meta.url), { type: 'module' }),
    timeoutMs = DEFAULT_TIMEOUT_MS,
  } = {}) {
    this.#workerFactory = workerFactory
    this.#timeoutMs = timeoutMs
  }

  get restartCount() {
    return this.#restarts
  }

  #ensureWorker() {
    if (this.#worker) return this.#worker
    const worker = this.#workerFactory()
    worker.onmessage = (event) => this.#onMessage(event.data)
    worker.onerror = (event) => this.#onError(event)
    this.#worker = worker
    return worker
  }

  #terminateWorker() {
    if (this.#worker) {
      this.#worker.onmessage = null
      this.#worker.onerror = null
      this.#worker.terminate()
      this.#worker = null
      this.#restarts += 1
    }
  }

  #clearActive(response) {
    if (!this.#active) return
    const current = this.#active
    this.#active = null
    clearTimeout(current.timer)
    current.resolve(response)
  }

  #onMessage(msg) {
    if (!this.#active || msg.id !== this.#active.id) {
      return
    }
    this.#clearActive(msg)
  }

  #onError(event) {
    const detail = event?.message ?? 'worker runtime error'
    this.#terminateWorker()
    if (this.#active) {
      this.#clearActive({ id: this.#active.id, ok: false, error: 'trap', detail })
    }
  }

  run({ seed, config, confirmed = false }) {
    const id = this.#nextId++
    if (this.#active) {
      this.#clearActive({
        id: this.#active.id,
        ok: false,
        error: 'cancelled',
        detail: 'superseded by a newer simulation request',
      })
    }

    const worker = this.#ensureWorker()
    return new Promise((resolve) => {
      const timer = setTimeout(() => {
        this.#terminateWorker()
        this.#clearActive({
          id,
          ok: false,
          error: 'timeout',
          detail: `simulation exceeded ${this.#timeoutMs} ms limit; worker restarted`,
        })
      }, this.#timeoutMs)

      this.#active = { id, resolve, timer }
      worker.postMessage({ id, seed, config, confirmed })
    })
  }

  dispose() {
    if (this.#active) {
      this.#clearActive({ id: this.#active.id, ok: false, error: 'cancelled', detail: 'client disposed' })
    }
    this.#terminateWorker()
  }
}
