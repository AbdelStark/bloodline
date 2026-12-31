# Status

As of 2026-12-31. If this page and the [issues](https://github.com/AbdelStark/bloodline/issues) differ, the issues are right.

v0.1.0 is released. Nothing is stable before version 1.0.

## Works today

| Part | State |
|---|---|
| Lean model | Event loop, disk, write-ahead log, monitors, Raft, Vein and Echo, with the binary log format |
| Simulator in Blood | Event loop, network, disk, faults, monitors, live loopback adapters, and freestanding WebAssembly module |
| Protocols in Blood | Echo, Raft (with planted bug modes), and Vein recovery (`examples/`) |
| Command line | `bloodline run`, `bloodline replay`, and `bloodline shrink` |
| Comparison of the engines | All 256 shared runs match byte for byte across Lean 4, Blood native, and Blood WebAssembly |
| Trace shrinker | Four-phase fault shrinker reducing planted Raft failures to minimal reproducers |
| Benchmarks | Native and WebAssembly throughput, memory, shrink times, and module size in `bench/baseline.json` |
| Proofs | The disk, Vein, at most one Raft leader for each term, log matching, and leader completeness in Raft |
| Visualizer | Interactive `/play/` page for any seed, with share links |
| Site charts | Benchmark charts and Lean proof status on `/benchmarks/` |
| Guides | Getting started, writing a protocol, faults, shrinking, Lean, and external libraries |
| Gates | Purity, axioms, workflow rules, documentation links, and the separation of model and implementation |

## Carried over

| Part | State |
|---|---|
| `sanguine` behind the Vein interface | [#65](https://github.com/AbdelStark/bloodline/issues/65), waiting for a tagged Blood 0.0.28 `VeinState` release |
| Lean proofs of WAL-1 to WAL-3 | Scheduled for v0.2 |

The [implementation tracker](../../docs/roadmap/IMPLEMENTATION.md) lists the work items.

## Limits that stay

bloodline is a development tool. Version 0.1 must not run in production clusters, and its reference protocols must not protect real data or keys.
