# RFC-0007: Online safety monitors

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M3

## Summary

Monitors read the event records of a run as they are appended and stop the run at the first safety violation. Protocols expose the facts monitors need through `Probe.emit`. The built-in monitors check election safety, log matching, commit agreement, durability of acknowledged writes, linearizability of the key-value history, and single use of signing indices.

## Motivation

FR5 requires pluggable safety checkers evaluated at every step, stopping with the failing seed and event index. PRD section 4 describes `check` as containing "safety and linearizability history monitors".

## Goals

- Every built-in property is decided online, in the browser as well as natively.
- Amortised constant work per record, apart from leader election and commit.
- Users can add a monitor without editing `core/`.

## Non-Goals

- Liveness.
- Linearizability of arbitrary objects.

## Proposed Design

### Observations

```blood
@derive(Copy, Eq, Show)
pub enum Observation {
    LeaderElected { term: u32 },
    SteppedDown { term: u32 },
    EntryAppended { term: u32, index: u64, digest: u64 },
    LogTruncated { from: u64 },
    EntryCommitted { term: u32, index: u64, digest: u64 },
    RequestAcked { id: u32, index: u64 },
    ReadServed { id: u32, applied: u64 },
    IndexIssued { id: u32, index: u64 },
    StatelessSigned { id: u32 },
}
```

Encoding in an `Observe` record, tag numbers from 1 in the order above:

| Tag | Observation | aux | a | b |
|---|---|---|---|---|
| 1 | `LeaderElected` | term | 0 | 0 |
| 2 | `SteppedDown` | term | 0 | 0 |
| 3 | `EntryAppended` | term | index | digest |
| 4 | `LogTruncated` | 0 | from | 0 |
| 5 | `EntryCommitted` | term | index | digest |
| 6 | `RequestAcked` | id | index | 0 |
| 7 | `ReadServed` | id | applied | 0 |
| 8 | `IndexIssued` | id | index | 0 |
| 9 | `StatelessSigned` | id | 0 | 0 |

Rules for emitters:

- **OBS-1.** `EntryAppended` is emitted when an entry enters the in-memory log, including once per recovered entry at boot. The digest is FNV-1a of the command bytes.
- **OBS-2.** A `Boot` record resets the monitor's view of that node's log.
- **OBS-3.** Indices start at 1 and are contiguous. A gap is reported as `MalformedObservation`.
- **OBS-4.** The first `EntryCommitted` for an index comes from a node that is currently leader. Followers may repeat it when they learn of the commit.
- **OBS-5.** `RequestAcked` is emitted when the reply would be released to the client, and carries the index of the log entry holding that request.

### Interface

```blood
@derive(Copy, Eq, Show)
pub struct Violation { kind: ViolationKind, node: u8, aux: u32, a: u64, b: u64 }

pub service Monitor {
    /// Called once per appended record, in order.
    fn observe(r: Record) -> Option<Violation>
}

/// Runs the monitors selected by `set`.
pub layer Builtin(set: MonitorSet): Monitor { .. }
```

A user adds a check with a wrapping layer, `layer Mine: Monitor needs { Monitor }`, that calls the inner monitor first. When a violation is returned, the engine appends a `Violation` record at once, lets the current handler finish, and ends the run. The violation's event index is the index of the record that triggered it, one less than that of the `Violation` record.

`MonitorSet` follows the protocol: Raft enables V1 to V6, Vein enables V7. `MalformedObservation` is always on.

### Built-in checks

| Kind | Name | Condition reported |
|---|---|---|
| 1 | `TwoLeaders` | `LeaderElected{t}` from a node, when another node was elected in term `t` |
| 2 | `LogMismatch` | Two logs hold an entry with the same index and term but different prefixes |
| 3 | `CommitDivergence` | `EntryCommitted` at an index already committed with a different term or digest |
| 4 | `CommittedEntryLost` | A leader elected in term `t` lacks an entry committed in a term lower than `t` |
| 5 | `StaleRead` | `ReadServed{applied}` where `applied` is lower than the highest acknowledged index |
| 6 | `OrderViolation` | `RequestAcked{id, index}` where `index` is not above the highest index acknowledged before request `id` was issued |
| 7 | `IndexReused` | `IndexIssued{index}` for an index already issued |
| 15 | `MalformedObservation` | OBS-3 or OBS-4 broken, or an acknowledgement of an unknown request or an uncommitted index |

The fields of `Violation`: `aux` is the term, or the request id for kinds 5 and 6; `a` is the index; `b` is the other node, or the expected value.

### State and algorithms

- **Shadow log per node:** a vector of `(term, digest, prefix)`, where `prefix_i = fnv1a(prefix_{i-1}, term_i, digest_i)` over little-endian bytes.
- **LogMismatch:** a map from `(index, term)` to the first prefix seen. Comparing prefixes checks the entire history up to that index in constant time.
- **CommittedEntryLost:** the committed sequence is stored as a vector of `(prefix, commit_term)`, where `commit_term` is the term led by the node that first reported the entry committed. On `LeaderElected{t}`, take the highest index whose `commit_term` is lower than `t` and compare the leader's shadow prefix there with the committed prefix. If the shadow log is shorter or the prefix differs, report the first differing index. The restriction to lower terms matters: delayed votes can make a node leader of term 2 after a leader of term 3 has committed entries, and Raft allows that.
- **Acknowledged-write durability** (FR5) follows from kinds 3 and 4, together with the rule that acknowledging an index above the highest committed one is `MalformedObservation`.

Maps are used for lookup only (DET-2).

### Linearizability

The key-value service has a natural witness, the order of the log. A history is linearizable if each acknowledged write takes effect at its log index, those indices respect real time, and each read reflects every write acknowledged before it. `OrderViolation` checks real-time order for writes. `StaleRead` checks reads: a lease read is served in the same event as its request, so invocation and response coincide. Commit agreement and log matching ensure all nodes agree on the witness. A general search such as Wing and Gong's is therefore not needed at run time.

The argument is specific to this service. To test the argument itself, a test-only check feeds complete histories to the linearizability checker in Blood's `verify` package and requires the same verdict.

### Failure modes

| Failure | Response |
|---|---|
| A protocol omits an observation | The monitors can miss a bug. Mitigated by OBS-3 and OBS-4, and by a test that each bug mode is caught. |
| A monitor traps | The run traps; reported as a harness bug |
| Two violations in one handler | Only the first is recorded |

## Alternatives Considered

- **Inspect protocol state directly.** Removes the trust in `Probe`, but every protocol would have to expose its internals through a common type, and `Protocol` could not stay generic. Rejected.
- **Check after the run.** Allows expensive algorithms, but the run no longer halts at the violation, and the browser would need a second pass.
- **Wing and Gong at run time.** Exponential in the worst case, and unnecessary given the witness.

## Drawbacks

- Monitors trust what protocols report about themselves.
- `StaleRead` depends on reads being served within the request event. A read-index protocol would need a new observation carrying the invocation point.

## Migration / Rollout

Interface and `MalformedObservation` in M2 with the engine; checks V1 to V7 in M3. The Lean engine implements the same monitors, since `Violation` records are part of the log.

## Testing Strategy

- For each kind, a hand-written record sequence that triggers it, and the closest sequence that does not.
- `LogMismatch`: logs that agree at `(index, term)` but differ two entries earlier.
- `CommittedEntryLost`: a late leader of a lower term without the entry passes; a leader of a higher term without it fails.
- `StaleRead`: a read at exactly the highest acknowledged index passes, one below fails.
- A custom wrapping monitor sees every record and can stop the run.
- Cross-check with `verify` on 1,000 short histories, half of them with one mutated acknowledgement index.
- 10,000 seeds of the correct Raft with no violation, as the pull-request version of the 100,000-seed gate.

## Open Questions

None.

## References

- FR5, PRD section 4 (`check`).
- D. Ongaro, J. Ousterhout, "In Search of an Understandable Consensus Algorithm", USENIX ATC 2014, figure 3.
- M. Herlihy, J. Wing, "Linearizability", TOPLAS 1990.
