# Status

As of 2026-12-30. If this page and the [issues](https://github.com/AbdelStark/bloodline/issues) differ, the issues are right.

There is no release, and nothing is stable before version 1.0.

## Works today

| Part | State |
|---|---|
| Lean model | Event loop, disk, write-ahead log, monitors, Raft, Vein and Echo, with the binary log format |
| Simulator in Blood | Event loop, network, disk, faults and monitors, with the same binary log |
| Echo in Blood | The first protocol that runs on it |
| Command line | `bloodline run` and `bloodline replay`, for `echo` |
| Comparison of the two engines | The shared `echo` runs match byte for byte |
| Planted bugs | In the model, the monitors find both Raft bugs, and the recordings show it |
| Proofs | The disk, Vein, at most one Raft leader for each term, and log matching in Raft |
| Gates | Purity, axioms, workflow rules, documentation links, and the separation of model and implementation |

## Specified, not built

| Part | Design |
|---|---|
| Raft and Vein in Blood (`examples/`) | [RFC-0009](../../docs/rfcs/RFC-0009-raft-reference.md), [RFC-0010](../../docs/rfcs/RFC-0010-vein-recovery.md) |
| The shrinker | [RFC-0008](../../docs/rfcs/RFC-0008-trace-shrinker.md) |
| `bloodline shrink` | [RFC-0013](../../docs/rfcs/RFC-0013-command-line.md) |
| The visualizer for any seed, with share links | [RFC-0014](../../docs/rfcs/RFC-0014-wasm-module-and-visualizer.md) |
| Benchmarks. No speed is claimed until they exist | [RFC-0015](../../docs/rfcs/RFC-0015-benchmarks.md) |

The [implementation tracker](../../docs/roadmap/IMPLEMENTATION.md) lists the work items.

## Limits that stay

bloodline is a development tool. Version 0.1 must not run in production clusters, and its reference protocols must not protect real data or keys.
