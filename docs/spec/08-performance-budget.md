# 08 Performance budget

## Why speed matters here

The chance of finding a rare bug grows with the number of events simulated. The M3 gate is 100,000 seeds of 20,000 events for each of four configurations: 8 billion events. At one million events per second that is 2 hours 13 minutes on one core, and about 35 minutes on four.

## Targets

Reference machine: the standard Linux x86-64 CI runner with 4 cores. Single thread unless stated. Workloads are defined in [RFC-0015](../rfcs/RFC-0015-benchmarks.md#workloads).

| Metric | Workload | Target | Floor |
|---|---|---|---|
| Native events/s, log off | `raft3-default` | 1,000,000 | 300,000 |
| Native events/s, log off | `raft5-storm` | 700,000 | 200,000 |
| Wasm events/s, log on | `raft3-default` | 400,000 | 100,000 |
| Simulated hours per wall second | `raft3-calm` | 0.5 | 0.1 |
| Peak heap per node, native | `raft3-default` | 2 MiB | 8 MiB |
| Shrink time | each planted bug | 10 s | 60 s |
| Module size, `gzip -9` | | 120 KiB | 200 KiB, hard gate |
| Page: link to first drawing | 20,000 events | 1 s | 3 s |
| Page: scrub to any record | 200,000 events | 16 ms | 50 ms |
| Lean emitter | shared set, 256 runs | 2 min | 5 min |

Missing a target opens an issue. Missing a floor blocks the milestone that delivers the component. Only module size is an automatic merge gate.

**RISK.** These numbers are extrapolated. The only measurement so far is the prototype in [evidence](evidence/README.md#measurements): about 15 million trivial handler calls per second natively and 9 million under wasm on a fast laptop. Real handlers encode messages, write records and touch a heap. Resolution: re-base the table from the first Raft benchmark, in the pull request that adds it.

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
