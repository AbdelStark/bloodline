# Status

As of 2026-12-30. If this page and the [issues](https://github.com/AbdelStark/bloodline/issues) differ, the issues are right.

There is no release, and nothing is stable before version 1.0.

## Works today

| Part | State |
|---|---|
| Lean model | Event loop, disk, write-ahead log, monitors, Raft, Vein and Echo, with the binary log format |
| Simulator in Blood | Event loop, network, disk, faults, monitors, live loopback adapters, and freestanding WebAssembly module |
| Protocols in Blood | Echo, Raft (with planted bug modes), and Vein recovery (`examples/`) |
| Command line | `bloodline run`, `bloodline replay`, `bloodline fuzz`, and `bloodline shrink` |
| Comparison of the engines | All 256 shared runs match byte for byte across Lean 4, Blood native, and Blood WebAssembly |
| Trace shrinker | Four-phase fault shrinker reducing planted Raft failures to minimal reproducers |
| Benchmarks | Native and WebAssembly throughput, memory, shrink times, and module size in `bench/baseline.json` |
| Proofs | The disk, Vein, at most one Raft leader for each term, and log matching in Raft |
| Gates | Purity, axioms, workflow rules, documentation links, and the separation of model and implementation |

## Specified, not built

| Part | Design |
|---|---|
| The interactive browser visualizer for any seed, with share links | [RFC-0014](../../docs/rfcs/RFC-0014-wasm-module-and-visualizer.md) |
| Interactive benchmark history charts on the site | [RFC-0015](../../docs/rfcs/RFC-0015-benchmarks.md) |

The [implementation tracker](../../docs/roadmap/IMPLEMENTATION.md) lists the work items.

## Limits that stay

bloodline is a development tool. Version 0.1 must not run in production clusters, and its reference protocols must not protect real data or keys.
