# RFC-0009: Raft reference protocol and planted bugs

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M3

## Summary

`examples/raft` is a replicated key-value store on Raft for clusters of three or five nodes, with leader leases for local reads. Two bug modes that compile without complaint, `VoteAmnesia` and `AckBeforeFsync`, produce split-brain and lost acknowledged writes. The protocol is specified closely enough for the Lean model to reproduce its logs.

## Motivation

PRD section 2 asks for a 3- and 5-node Raft-style replicated state machine with a toggleable classic bug. PRD M3 requires those bugs to be caught and shrunk, and the fixed implementation to pass 100,000 seeds. FR7 requires proofs of election safety and log matching for the reference model.

## Goals

- Safe under every fault the simulator injects for this protocol.
- Each bug mode is one small deviation at one named place in the code.
- The step logic is shared between the proved Lean model and the emitter.

## Non-Goals

- Membership change, snapshots, log compaction, pre-vote, leadership transfer.
- Throughput. There is no pipelining.

## Proposed Design

### Constants

| Name | Value |
|---|---|
| `T_MIN` | 150,000 µs |
| election timeout | `T_MIN + Rng.below(T_MIN)` |
| heartbeat interval | 50,000 µs |
| `MAX_ENTRIES` per message | 16 |
| `DRIFT_BOUND` | 100,000 ppm, the maximum the config allows |
| `LEASE` | `T_MIN * (1_000_000 - DRIFT_BOUND) / (1_000_000 + DRIFT_BOUND)` = 122,727 µs |

Timers: 0 election, 1 heartbeat.

### State

```blood
pub enum RaftBug { None, VoteAmnesia, AckBeforeFsync }
priv enum Role { Follower, Candidate, Leader }

pub linear struct RaftNode {
    priv id: u8, priv n: u8, priv bug: RaftBug,
    // persistent, rebuilt from the log at boot
    priv wal: Wal, priv term: u32, priv voted_for: Option<u8>, priv log: Vec<LogEntry>,
    // volatile
    priv role: Role, priv commit: u64, priv applied: u64,
    priv votes: u8,                          // bit set
    priv next: [u64; 8], priv matched: [u64; 8],
    priv ack_sent_at: [u64; 8],              // leader clock time of the newest round each peer acknowledged
    priv last_leader_contact: Option<u64>,   // own monotonic time
    priv lease: Option<Lease>,
    priv kv: Kv,
}
priv struct LogEntry { term: u32, id: u32, arg: u64 }
```

`id == u32.MAX` marks the no-op entry that each new leader appends.

### Commands

`arg` is the request argument drawn by the engine. Bit 0 chooses the operation: 0 write, 1 read. Bits 1 and 2 choose one of four keys. For a write, the value is `arg >> 3`. No de-duplication is needed. The engine delivers each request once, at one instant, so only nodes that are leader at that instant can propose it. If there are two, with terms `t < u`, the later leader's log at that point does not contain the other's entry, and by log matching no log can hold both.

### Log records

Payloads in the write-ahead log of RFC-0005, file 0, little-endian:

| Type byte | Fields |
|---|---|
| 1 `HardState` | term u32, voted_for u8 (255 for none) |
| 2 `Append` | index u64, term u32, id u32, arg u64 |
| 3 `Truncate` | from u64 |

Recovery replays them in order. A record that is well framed but cannot be decoded is a harness bug and traps, because the CRC chain has already accepted it.

### Messages

First byte is the type, then little-endian fields:

| Type | Fields |
|---|---|
| 1 `RequestVote` | term u32, last_index u64, last_term u32 |
| 2 `VoteReply` | term u32, granted u8 |
| 3 `AppendEntries` | term u32, prev_index u64, prev_term u32, commit u64, sent_at u64, count u8, then count entries of term u32, id u32, arg u64 |
| 4 `AppendReply` | term u32, ok u8, match_index u64, sent_at u64 |

`sent_at` is the leader's own clock, echoed back untouched. Followers do not interpret it.

### Behaviour

The rules are those of the Raft paper, figure 2, with the following fixed choices. Lean and Blood must agree on every operation, so an ambiguity found while writing the Lean handlers is resolved here first. In every handler the order is: update memory, commit one `WalBatch` with all persistent changes, then send frames in ascending peer order.

1. **Boot.** Open the log, rebuild state, emit `EntryAppended` per entry, become follower, set `last_leader_contact = Some(0)`, arm the election timer. A restarted node therefore withholds votes for `T_MIN`, since it may have promised a lease before the crash.
2. **Vote withholding.** If `last_leader_contact` is within `T_MIN` of now, or the node is a leader holding a valid lease, drop `RequestVote` without a reply and without adopting its term. This is required for lease safety.
3. **Election timer.** If not leader: increment the term, vote for self, persist, ask all peers. Re-arm.
4. **Higher term in any other message.** Adopt it, clear the vote, become follower, release the lease, persist. Emit `SteppedDown` if the node was leader.
5. **Winning.** On a majority, become leader, emit `LeaderElected`, append a no-op of the new term, persist, replicate.
6. **AppendEntries.** Reject if the previous entry does not match, returning `match_index = min(prev_index - 1, last_index)` as a hint. Truncate only on an actual conflict. An older, shorter message must not remove entries.
7. **Commit.** A leader advances `commit` to the highest index replicated on a majority whose entry is of its own term. The leader counts itself only after its own fsync. It emits `EntryCommitted` per entry, then applies, then `RequestAcked` for write entries it proposed in this incarnation.
8. **Lease.** Replies whose term differs from the current one are ignored, so an echoed `sent_at` always comes from this leadership and this incarnation's clock. Let `s` be the newest `sent_at` acknowledged by a majority, counting the leader's own clock as the newest. The lease expires at `s + LEASE`. `Lease.acquire` on the first majority, `Lease.renew` afterwards.
9. **Reads.** A leader serves a read in the request event if its lease is valid and it has committed an entry of its own term. It emits `ReadServed{id, applied}`. Otherwise it ignores the request.
10. **Requests at non-leaders** are ignored. The engine multicasts requests, and there are no retries.
11. **Replication.** On election `next[p] = last_index + 1` (before the no-op) and `matched[p] = 0`. *Replicating to `p`* means sending one `AppendEntries` with up to `MAX_ENTRIES` entries starting at `next[p]`, possibly none. The leader replicates to every peer after winning, after appending a request, and on each heartbeat timer. On a successful reply, `matched[p] = max(matched[p], match_index)` and `next[p] = matched[p] + 1`. On a rejection, `next[p] = max(1, min(next[p] - 1, match_index + 1))`. After either, if `next[p] <= last_index`, it replicates to `p` once. `next` is never advanced before a reply.
12. **Replies.** A lower-term `RequestVote` or `AppendEntries` is answered with the current term, `granted = 0` or `ok = 0`, and `match_index = 0`. A vote refused because of the log or an earlier vote is answered with `granted = 0`. A successful append returns `match_index = prev_index + count`. A follower sets `commit = max(commit, min(leader commit, match_index))` and emits `EntryCommitted` for each new index.
13. **Timers.** The election timer is re-armed on granting a vote, on any `AppendEntries` of the current term, and when it fires. Winning cancels it and arms the heartbeat timer, which re-arms on firing. Stepping down cancels the heartbeat timer and arms the election timer.
14. **Persistence.** A `HardState` record is written only if the term or vote changed. The batch order is `HardState`, `Truncate`, then `Append` in index order.

### Why the lease is safe

A follower that answers a round sent at leader time `s` heard it no earlier than that, and withholds votes for `T_MIN` on its own clock afterwards. In real time this lasts at least `T_MIN / (1 + d)`, where `d` is the drift bound. The leader treats the lease as valid for `LEASE` on its own clock, which lasts at most `LEASE / (1 - d)` of real time. `LEASE = T_MIN * (1 - d) / (1 + d)` makes the two equal. A quorum of withheld votes prevents any other leader from being elected in that window. The leader's own vote is covered by rule 2, and by rule 1 if it restarts.

Leases rest on the drift bound. The config cannot exceed it, and wall-clock jumps do not affect the monotonic clock. The lease argument is tested, not proved in Lean.

### Bug modes

| Mode | Deviation | Consequence | Caught as |
|---|---|---|---|
| `VoteAmnesia` | Rules 3 and 4 and vote grants `stage` the `HardState` record, send, then `abandon` the staged batch | A node that crashes forgets its vote and votes again in the same term | `TwoLeaders` |
| `AckBeforeFsync` | Rule 6 `stage`s appended entries, replies, then `abandon`s | An acknowledged entry disappears from a majority | `CommittedEntryLost`, `CommitDivergence` or `LogMismatch` |

With `VoteAmnesia` the no-op at the start of a term is still synced, so the log itself is not at fault. In both modes a later synced commit on the same file also makes the staged bytes durable, because `fsync` covers the whole file. The bug therefore needs a crash inside the window, which is realistic.

For the shrinker, a violation of any kind in the table is a valid starting point, and the kind found first is the one preserved.

### Failure modes

| Failure | Response |
|---|---|
| Malformed message | Trap. The network never corrupts payloads, so this is a protocol bug. |
| Log grows past `FILE_MAX` | Prevented by validation: with `max_events` at the 10,000,000 maximum a long run could exceed it, so the Raft layer stops accepting writes at 100,000 entries. |
| No quorum | No progress and no violation |

## Alternatives Considered

- **Viewstamped Replication.** Comparable, and used by at least one production system tested this way. Raft is specified by name in the PRD and is better known to readers of the visualizer.
- **Read-index reads instead of leases.** Safe without a clock assumption. Rejected because the PRD asks for held leader leases, and because leases make clock drift matter.
- **Bugs implemented as patches or separate protocols.** A flag at a named site keeps the correct and faulty versions together and lets the browser toggle them.
- **Wiping disks to force split-brain.** Would violate the storage contract, so the finding would not be a protocol bug.

## Drawbacks

- Dropping requests at non-leaders means some requests are never answered.
- Every handler that changes state costs one fsync.

## Migration / Rollout

M3. The Lean version lands in M1 and defines the golden logs.

## Testing Strategy

- Unit tests per rule using scripted messages, including: a delayed shorter `AppendEntries` does not truncate; an entry from an earlier term on a majority is not committed until one of the current term is (paper, figure 8).
- 3 and 5 nodes, `default` and `storm`: 10,000 seeds in pull requests, 100,000 nightly and before release, with no violation.
- Vacuity checks over the seed set: at least one run each with a leader change after a crash, a truncation, a served read, and a withheld vote.
- Each bug mode is found within 10,000 seeds of 20,000 events on `default` (RISK below), and at a recorded golden seed.
- Lease: at drift +100,000 and -100,000 ppm on opposite nodes, no `StaleRead`. With `LEASE` set to `2 * T_MIN` in a test-only build, `StaleRead` is found.

**RISK:** detection rates of the planted bugs depend on the profile and are not measured yet. If a bug is not found within the search budget, the resolution is to tune the `default` profile, not the bug.

## Open Questions

None beyond OQ-1 (log refinement proof, RFC-0005) and OQ-2 (shrink thresholds, RFC-0008).

## References

- PRD section 2 (showcase targets), FR5, FR7, M3.
- D. Ongaro, "Consensus: Bridging Theory and Practice", PhD thesis, Stanford 2014, sections 3, 4.2.3 and 6.4.1.
