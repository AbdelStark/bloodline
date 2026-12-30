# 03 Data model

## Units and widths

| Quantity | Type | Unit or range |
|---|---|---|
| Time, durations | `u64` | microseconds, at most 2^40 |
| Clock drift | `i64` | parts per million, within ±100,000 |
| Probability | `u32` | parts per million, 0 to 1,000,000 |
| Node, file, timer | refined `u8` | below 8, 4, 8 |
| Term, incarnation, request id | `u32` | |
| Log index | `u64` | from 1 |
| Seed, draw, fault identifier, digest | `u64` | |

There are no floats. Encoded integers are little-endian. In JSON, any value that can exceed 2^53 is a decimal string, and hashes are 16 hex digits.

## Entities

| Entity | Mutability | Owner | Defined in |
|---|---|---|---|
| `Config` | immutable value | caller | RFC-0006 |
| `FaultFilter` | immutable value | caller | RFC-0002 |
| `World` | mutated by the engine only | one run | RFC-0003 |
| `File`, `Fragment` | mutated by disk operations and crashes | `World` | RFC-0004 |
| Protocol state | mutated by its layer | protocol layer | RFC-0001 |
| Tokens | linear | the code that created them | RFC-0005 |
| `Record` | immutable once appended | log | RFC-0006 |
| Monitor state | mutated in `observe` | monitor layer | RFC-0007 |
| Plan | immutable document | user | RFC-0008 |

## Life cycle of a node

```
          Boot                    crash point or ArmCrash
  down ─────────► up(incarnation i) ─────────► dead ─► down(incarnation i+1)
                                                 on_crash, disk resolution
```

A node starts down, with incarnation 0, and its first `Boot` is at time 0. While down it receives nothing: messages are recorded as `Discard`, and timers are void. `dead` lasts only until the current handler returns.

## Named invariants

| ID | Statement | Checked by |
|---|---|---|
| INV-ORDER | Events are processed in increasing `(time, seq)`, and `seq` is unique | unit, conformance |
| INV-KEYED | A draw depends only on seed, identifier and lane | unit, conformance |
| INV-SUPPRESS | Suppressing a fault changes no draw | property |
| INV-DEAD | After `Crash`, an incarnation has no further effect | exhaustive crash-point test |
| INV-BEFORE | A failed operation had no effect | exhaustive crash-point test |
| INV-ONCE | `on_crash` runs once per crashed incarnation | unit |
| DISK-1 | A crash preserves bytes that no unsynced write covers | Lean, property |
| DISK-2 | A crash right after fsync loses nothing | Lean, property |
| DISK-3 | A covered byte is old or written, never invented | Lean, property |
| WAL-1 | Recovery returns a prefix of what was written | exhaustive, property |
| WAL-2 | That prefix includes everything committed | exhaustive, property |
| WAL-3 | A rejected record never returns | exhaustive, property |
| RAFT-1 | At most one leader per term | Lean, monitor V1 |
| RAFT-2 | Logs that agree at an index and term agree before it | Lean, monitor V2 |
| VEIN-1 | Recovery resumes above every issued index, under ASM-ANCHOR | Lean, monitor V7 |
| VEIN-2 | Issued indices strictly increase over a run | Lean, monitor V7 |

Monitors V1 to V7 are the violation kinds of [RFC-0007](../rfcs/RFC-0007-online-monitors.md#built-in-checks).

## Schema versions

| Schema | Version | Bump when |
|---|---|---|
| Config | 1 | A field, bound, profile meaning or engine behaviour changes what an encoded config produces |
| Event log | 1 | Record layout or the meaning of a kind changes |
| Plan | `/1` | A field is removed or redefined |
| Run report | `/1` | same |
| Benchmark result | `/1` | same |
| Wasm ABI | 1 | An exported signature or status changes |

Readers reject versions they do not know. There is no silent upgrade. Adding a JSON field is not a version change, and readers ignore unknown fields.

Since the config version stands for behaviour, every release that changes golden hashes increments it, and the site keeps the older module for older links ([RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md#compatibility)). Before v0.1.0 the version stays at 1 and links may break.
