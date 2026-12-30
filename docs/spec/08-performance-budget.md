# 08 Performance budget

## Why speed matters here

The chance of finding a rare bug grows with the number of events simulated. The M3 gate is 100,000 seeds of 20,000 events for each of four configurations: 8 billion events. At one million events per second that is 2 hours 13 minutes on one core, and about 35 minutes on four.

## Targets

Reference measurement: Apple M4 Max (macOS arm64, Blood 0.0.28, single thread, 200,000 events across seeds 1 to 10, 5 measured samples after 1 warm-up, `bench/baseline.json`). Workloads are defined in [RFC-0015](../rfcs/RFC-0015-benchmarks.md#workloads).

| Metric | Workload | Measured | Target | Floor |
|---|---|---|---|---|
| Native events/s, log off | `raft3-default` | 269,313 | 500,000 | 200,000 |
| Native events/s, log off | `raft5-storm` | 154,608 | 300,000 | 100,000 |
| Wasm events/s, log on | `raft3-default` | 80,761 | 150,000 | 50,000 |
| Simulated hours per wall second | `raft3-calm` | 0.42 | 0.5 | 0.1 |
| Peak RSS per node, native | `raft3-default` | 16.6 MiB | 12 MiB | 24 MiB |
| Shrink time | each planted bug | 0.29 s / 0.88 s | 10 s | 60 s |
| Module size, `gzip -9` | `module` | 104.7 KiB | 120 KiB | 200 KiB, hard gate |
| Page: link to first drawing | 20,000 events | pending M5 visualizer | 1 s | 3 s |
| Page: scrub to any record | 200,000 events | pending M5 visualizer | 16 ms | 50 ms |
| Lean emitter | shared set, 256 runs | 25.8 s (3 engines) | 2 min | 5 min |

Missing a target opens an issue. Missing a floor blocks the milestone that delivers the component. Only module size is an automatic merge gate.

The original table was extrapolated from a trivial prototype (15 million empty handler calls per second). Rebased here from `bench/baseline.json`: at 20,000 events `raft3-default` reaches 907,025 events/s natively, while at 200,000 events without log compaction (a v0.1 non-goal in [00 Overview](00-overview.md#non-goals-for-v01)) growing WAL files lower sustained throughput to 269,313 events/s natively and 80,761 events/s under wasm32 with full logging enabled. Every rebased floor is met.

The simulated-time target follows from event density. With three nodes, `calm` produces a few hundred events per simulated second, so one million events cover roughly 0.5 to 1 simulated hours.

## Cost model

Per event: one heap pop and push, one or two uncontended locks, a payload copy, one to three draws of three multiplications each, a 32-byte record if logging, monitor work, and 32 bytes of FNV-1a. The hash is byte-serial, at about one nanosecond per byte, so roughly 30 ns per record. It is the first candidate to optimise if the target is missed, and because it defines the format, changing it is a log version change.

## Memory

| Structure | Bound |
|---|---|
| Queue | Outstanding events. For Raft: peers times messages in flight, plus one timer entry per re-arm not yet expired |
| Log | 32 bytes per record; about 1.5 records per event expected |
| Files | 16 MiB each by contract; Raft stays below 5 MiB |
| Monitor maps | One entry per distinct `(index, term)` |

Stale timer entries remain in the queue until their time comes. Heartbeats re-arm the election timer often, so they dominate the queue: about `timeout / heartbeat`, or 3 to 6 per follower. This is accepted.

## Method

- Local work compares instruction counts and allocations with `blood profile --save` and `--compare`, which is stable on a laptop.
- CI reports medians with quartiles ([RFC-0015](../rfcs/RFC-0015-benchmarks.md#gates)).
- An optimization pull request states the workload, the before and after figures, and passes conformance with an unchanged oracle ([RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md#change-isolation)).
- No optimization is made before its component passes conformance.
