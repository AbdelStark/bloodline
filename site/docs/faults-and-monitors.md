# Faults and monitors

A run has two parts that work against each other. Faults make the world unreliable, and monitors watch whether the protocol keeps its promises.

## Faults

| Fault | What happens | `default` | `storm` |
|---|---|---|---|
| Drop | A message disappears | 1% | 10% |
| Duplicate | A message arrives twice | 0.5% | 5% |
| Reorder | A message is held back | 2%, up to 20 ms | 20%, up to 50 ms |
| Partition | Some links stop working for a period | 10% | 30% |
| Crash | A node loses power, also inside a disk operation | 5% | 20% |
| Drift | The clock of a node runs fast or slow | up to 200 ppm | up to 10,000 ppm |
| Clock jump | The wall clock jumps by up to 5 seconds | 1% | 10% |
| Sector lost | After a crash, a sector that was not synced is gone | 30% | 50% |
| Sector torn | After a crash, only the first part of a sector is there | 10% | 30% |
| Rollback | A disk returns an older state | 0% | 0% |

[RFC-0006](../../docs/rfcs/RFC-0006-event-log-and-config-codec.md#named-profiles) has the profiles, and [RFC-0003](../../docs/rfcs/RFC-0003-scheduler-and-fault-engine.md) says exactly when each fault is drawn.

## Each fault has a name

Most simulators take the next number from a random stream for each decision. If the protocol then sends one message more, every later decision changes.

bloodline computes each decision from the seed and a key: which fault, which link, which message. A small change to the protocol leaves the other faults where they were. It is also what will make it possible to remove faults one at a time until only the cause is left. See [RFC-0002](../../docs/rfcs/RFC-0002-keyed-randomness.md).

## Monitors

A monitor reads each record when it is written. At the first broken promise it adds a violation, and the run ends.

| Monitor | Reports |
|---|---|
| `TwoLeaders` | A second leader in one term |
| `LogMismatch` | Two logs that agree on an entry and not on what comes before it |
| `CommitDivergence` | Two different entries committed at one position |
| `CommittedEntryLost` | A new leader without an entry that was committed earlier |
| `StaleRead` | A read that misses a confirmed write |
| `OrderViolation` | A confirmed request in front of an earlier one |
| `IndexReused` | A position issued twice |
| `MalformedObservation` | A protocol that reports impossible things |

See [RFC-0007](../../docs/rfcs/RFC-0007-online-monitors.md).

## What a clean run means

It means that this seed, with this configuration, broke nothing that a monitor watches. Monitors check safety. They do not notice a cluster that stops making progress.
