# 01 Architecture

## Layers

```
   cli/        bench/        wasm/ ── site/ (JavaScript)
     └───────────┴─────────────┘
                 │  run, shrink
        ┌────────┴─────────┐
   examples/            core/
   raft, vein ───────►  effects  ◄── sim, check, shrink
                          ▲
                        live/

   spec/ (Lean) ── same bytes ── conformance/ ── same bytes ── core + examples
```

Dependencies point from the outer packages to `core/`. `core/` depends on nothing. Inside `core/`, `sim`, `check` and `shrink` depend on `effects`; `shrink` depends on the types of `sim`, and `sim` on the interface of `check`. `spec/` shares no code with the Blood packages. They meet only in `conformance/`.

## Modules

| Module | Path | Responsibility | RFC |
|---|---|---|---|
| effects | `core/effects` | Service signatures, `Crash`, linear tokens, `Wal` | 0001, 0005 |
| sim | `core/sim` | Config, keyed randomness, event loop, network, disk, clocks, log writer | 0002, 0003, 0004, 0006 |
| check | `core/check` | `Monitor` service and built-in checks | 0007 |
| shrink | `core/shrink` | Delta debugging, plan type | 0008 |
| examples | `examples/raft`, `examples/vein`, `examples/echo` | Reference protocols with bug modes; conformance workload; `run_protocol` | 0009, 0010, 0012 |
| live | `live/` | Smoke-test layers over the host | 0001 |
| cli | `cli/` | Commands, parallel seeds, plan files | 0013 |
| wasm | `wasm/` | Three exported functions | 0014 |
| bench | `bench/` | Workloads and result documents | 0015 |
| site | `site/` | Landing page, documentation, visualizer | 0014 |
| spec | `spec/` | Lean model, proofs, emitter | 0011 |
| conformance | `conformance/` | Seeds, golden table, comparison, compile-fail cases, source gates | 0012 |

Capabilities per package are listed in [RFC-0001](../rfcs/RFC-0001-effect-boundary.md#packages-and-capabilities).

## Data flow of one run

1. A caller supplies `Config`, a seed and a `FaultFilter`. `Config.validate` rejects bad input before anything runs.
2. `run_protocol` provides the simulated layers, the protocol layer and the monitors, and calls `run`.
3. The engine pops the earliest event, applies any fault bound to it, and calls one `Protocol` method.
4. The protocol calls services. Each visible call passes the crash-point hook, changes the world, appends a record, and may push events.
5. Each appended record goes to the monitors. The first violation ends the run.
6. The engine appends final disk images and `End`, and returns `RunResult`.

Everything downstream works from the result: the CLI prints it, the shrinker reruns with a smaller filter, the browser draws the log, and the conformance tool compares bytes.

## Concurrency

A run is single-threaded and shares nothing. The CLI runs separate seeds on pool threads. The browser runs one simulation at a time in one worker. Locks inside the simulated layers exist because Blood layers hold mutable state behind them; they are never contended.

## Determinism boundary

Inside the boundary are `core/` and `examples/`: no host access, no floats, no threads, no container iteration order (rules DET-1 to DET-5 in [RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md#determinism-rules)). Outside it are timing, parallelism, files and drawing, none of which can feed back into a run.

## External dependencies

| Dependency | Constraint | Used for | Reason for the constraint |
|---|---|---|---|
| Blood | exactly 0.0.28 | all Blood packages | No compatibility before 1.0 |
| Lean | exactly 4.37.1 | `spec/` | Proof scripts are version-sensitive |
| Node.js | 24.x | scripts, wasm runner | WebAssembly and `node --test` without packages |
| Clang with wasm32, `wasm-ld` | Ubuntu 24.04 packages in CI | wasm link step | Required by Blood |
| One Markdown renderer | exact, lockfile | site build | Avoids writing one |

From the Blood standard library, `core/` uses `Vec`, `Map`, `BinaryHeap`, `Shared` and `Mutex`, `std.rand` (SplitMix64), and `std.hash` (FNV-1a, CRC-32C). The last two are pinned by test vectors.

## Extension points

| Extension | How |
|---|---|
| A new protocol | A layer for `Protocol`; call `run` |
| A new check | A wrapping layer for `Monitor` |
| A new fault | A reserved kind in RFC-0002 and a new config version |
| Another environment | Layers for the five services |
