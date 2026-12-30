# 10 Glossary

| Term | Meaning |
|---|---|
| Anchor | The second copy of the signing high-water mark, assumed safe from rollback when the first is not ([RFC-0010](../rfcs/RFC-0010-vein-recovery.md)) |
| Armed | Said of a node that will crash after a given number of further visible operations ([RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md)) |
| Batch | Records written to the log together and made durable by one fsync ([RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md)) |
| Capability | A host facility a Blood package may use, listed in `caps` in its manifest |
| Chaos config | See Config |
| Config | The 80-byte description of protocol, bug mode, budget and fault rates ([RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md)) |
| Conformance | Byte equality of logs from the Lean, native and wasm engines ([RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md)) |
| Crash | Loss of power on one node. Volatile state is lost; pending fragments meet their fates. Also the Blood error type that reports it. |
| Dead | State of an incarnation between its crash and the end of its current handler |
| Draw | A 64-bit pseudorandom value that is a function of seed, identifier and lane ([RFC-0002](../rfcs/RFC-0002-keyed-randomness.md)) |
| Durable image | The bytes of a file that survive any crash |
| Epoch | A fixed interval of simulated time, 500 ms in the named profiles, to which partitions, crashes and jumps are assigned |
| Event | An entry in the queue: a boot, message delivery, timer, request, epoch start, crash or clock jump |
| Event index | Position of a record in the log, from 0 |
| Fate | What a crash does to a pending fragment: keep, lose or tear |
| Fault | A deviation from the healthy path that the shrinker can suppress. It has an identifier. |
| Filter | The set of faults allowed to fire in a run |
| Fragment | The part of a write that falls in one 512-byte sector |
| Golden | Produced by the Lean emitter and stored as the expected result |
| Handler | A method of `Protocol`, run to completion in zero simulated time |
| Healthy path | The outcome of a decision when its fault does not fire |
| Incarnation | One period of a node between boot and crash, numbered from 0 by the engine. The write-ahead log keeps its own count, from 1. |
| Lane | Index separating several draws made for one decision |
| Layer | A Blood implementation of a service |
| Lease | A leader's time-limited right to serve reads locally |
| Linear type | A type whose values must be consumed exactly once |
| Monitor | A checker that reads records as they are appended ([RFC-0007](../rfcs/RFC-0007-online-monitors.md)) |
| Observation | A fact a protocol reports through `Probe` |
| Oracle | The specification, golden table, seeds and fixtures that implementations are compared with |
| Pending | Written but not fsynced |
| Plan | A file with config, seed and a fault list that replays a shrunk failure ([RFC-0008](../rfcs/RFC-0008-trace-shrinker.md)) |
| Profile | A named config: `calm`, `default` or `storm` |
| Protocol | The code under test, a layer for the `Protocol` service |
| Record | A 32-byte entry in the event log |
| Rollback | A fault that returns file 0 to an earlier synced state |
| Seed | The 64-bit number that, with a config, determines a run |
| Service | A Blood interface whose implementation is supplied by the caller's environment |
| Step | One event taken from the queue |
| Token | A value of a linear type that stands for an unfinished obligation |
| Trace hash | FNV-1a, 64-bit, of the whole log |
| VeinState | `sanguine`'s service for signing indices. The harness interface here is named `Vein`. |
| Violation | A broken safety property reported by a monitor |
| Visible operation | `Net.send`, `Disk.write` or `Disk.fsync`: the points at which a crash can occur |
| Volatile image | The bytes a node reads: the durable image with pending writes applied |
