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

Dependencies point from the outer packages to `core/`: `cli/`, `bench/`, and `wasm/` call `run` and `shrink` and depend on both `examples/` and `core/`, while `site/` (JavaScript) consumes the `wasm/` module. `examples/` (`raft`, `vein`) and `live/` depend on `effects` inside `core/`. `core/` depends on nothing. Inside `core/`, `sim`, `check` and `shrink` depend on `effects`; `shrink` depends on the types of `sim`, and `sim` on the interface of `check`. `spec/` (Lean) shares no code with the Blood packages; it meets `core/` and `examples/` only in `conformance/`, which compares their emitted event-log bytes.

## Modules

| Module | Path | Responsibility | RFC |
|---|---|---|---|
| effects | `core/effects` | Service signatures, `Crash`, linear tokens, `Wal` | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md), [RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md) |
| sim | `core/sim` | Config, keyed randomness, event loop, network, disk, clocks, log writer | [RFC-0002](../rfcs/RFC-0002-keyed-randomness.md), [RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md), [RFC-0004](../rfcs/RFC-0004-crash-consistent-disk.md), [RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md) |
| check | `core/check` | `Monitor` service and built-in checks | [RFC-0007](../rfcs/RFC-0007-online-monitors.md) |
| shrink | `core/shrink` | Delta debugging, plan type | [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md) |
| examples | `examples/raft`, `examples/vein`, `examples/echo` | Reference protocols with bug modes; conformance workload; `run_protocol` | [RFC-0009](../rfcs/RFC-0009-raft-reference.md), [RFC-0010](../rfcs/RFC-0010-vein-recovery.md), [RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md) |
| live | `live/` | Smoke-test layers over the host | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md) |
| cli | `cli/` | Commands, parallel seeds, plan files | [RFC-0013](../rfcs/RFC-0013-command-line.md) |
| wasm | `wasm/` | Three exported functions | [RFC-0014](../rfcs/RFC-0014-wasm-module-and-visualizer.md) |
| bench | `bench/` | Workloads and result documents | [RFC-0015](../rfcs/RFC-0015-benchmarks.md) |
| site | `site/` | Landing page, documentation, visualizer | [RFC-0014](../rfcs/RFC-0014-wasm-module-and-visualizer.md) |
| spec | `spec/` | Lean model, proofs, emitter | [RFC-0011](../rfcs/RFC-0011-lean-specification.md) |
| conformance | `conformance/` | Seeds, golden table, comparison, compile-fail cases, source gates | [RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md) |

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
| Blood `verify` | exactly 0.0.28 (locked to Blood) | `core/` property tests | Ships with the pinned Blood release; avoids version skew |
| Lean | exactly 4.37.1 | `spec/` | Proof scripts are version-sensitive |
| Node.js | 24.x | scripts, wasm runner | WebAssembly and `node --test` without packages |
| Clang with wasm32, `wasm-ld` | `clang` / `lld` 18.x (Ubuntu 24.04 LTS packages in CI) | wasm link step | Matches Blood 0.0.28's LLVM 18 backend and provides the wasm32 linker |
| `marked` | 15.x, pinned exact in `site/package-lock.json` | site build (Markdown rendering) | Zero transitive dependencies and minimal footprint; avoids writing a renderer |
| `playwright` (with Chromium and Firefox) | 1.x, pinned exact in CI lockfile | `site/` headless browser tests in CI | Drives pinned Chromium and Firefox for golden-link replay tests without shipping in the site |

From the Blood standard library, `core/` uses `Vec`, `Map`, `BinaryHeap`, `Shared` and `Mutex`, `std.rand` (SplitMix64), and `std.hash` (FNV-1a, CRC-32C). The last two are pinned by test vectors.

## Extension points

| Extension | How |
|---|---|
| A new protocol | A layer for `Protocol`; call `run` |
| A new check | A wrapping layer for `Monitor` |
| A new fault | A reserved kind in [RFC-0002](../rfcs/RFC-0002-keyed-randomness.md) and a new config version |
| Another environment | Layers for the five services |
