# RFC-0005: Linear crash tokens and write-ahead log

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M2

## Summary

`WalBatch`, `StagedBatch`, `Lease` and `Frame` are linear types. Each stands for an obligation that a crash must not silently drop. The compiler refuses code that lets one fall out of scope, including along the failure edge of an operation that can crash. The RFC also fixes the write-ahead log format, whose record chain prevents an old tail from coming back to life after recovery.

## Motivation

FR4 requires crash transitions to route every live token through an explicit rollback or discard path, checked by negative compile tests. The check was prototyped on Blood 0.0.28 ([evidence](../spec/evidence/README.md)):

- A live token at a call ending in `?` is refused with `linear_not_consumed`, because the failure edge would drop it.
- `errdefer WalBatch.discard(move b)` followed later by `WalBatch.commit(move b)` is refused with `use_after_move`. A deferred cleanup cannot guard a token that is later moved on the success path.

The second result rules out the usual cleanup idiom. The API is shaped around it.

## Goals

- Forgetting a token is a compile error on every path.
- A commit is one call that consumes its batch whether or not it crashes.
- Recovery returns a prefix of the appended records that includes every record whose commit returned.

## Non-Goals

- Log compaction and segment rotation. Runs are bounded, and so is `FILE_MAX`.
- Proving the log format in Lean. See [Open Questions](#open-questions).

## Proposed Design

### Tokens

```blood
/// Records collected in memory. Nothing has reached the disk.
pub linear struct WalBatch { priv records: Vec<Vec<u8>> }
pub fn WalBatch.begin() -> WalBatch
pub fn WalBatch.add(mut b: WalBatch, payload: [u8])
/// Writes and syncs. Consumes the batch on success and on crash.
pub fn WalBatch.commit(move b: WalBatch, mut w: Wal) needs { Disk } fails { Crash }
/// Writes without syncing.
pub fn WalBatch.stage(move b: WalBatch, mut w: Wal) -> StagedBatch needs { Disk } fails { Crash }
pub fn WalBatch.discard(move b: WalBatch)

/// Written, not durable.
pub linear struct StagedBatch { priv end: u64 }
pub fn StagedBatch.sync(move s: StagedBatch, w: Wal) needs { Disk } fails { Crash }
pub fn StagedBatch.abandon(move s: StagedBatch)

/// Leadership held until `expires_us` on the local monotonic clock.
pub linear struct Lease { priv term: u32, priv expires_us: u64 }
pub fn Lease.acquire(term: u32, expires_us: u64) -> Lease
pub fn Lease.renew(mut l: Lease, expires_us: u64)       // never moves the expiry backwards
pub fn Lease.valid_at(l: Lease, mono_us: u64) -> bool
pub fn Lease.release(move l: Lease) -> u32              // returns the term

/// An encoded message that has not been sent.
pub linear struct Frame { priv to: NodeId, priv payload: Vec<u8> }
pub fn Frame.new(to: NodeId, move payload: Vec<u8>) -> Frame
pub fn Frame.send(move f: Frame) needs { Net } fails { Crash }
pub fn Frame.discard(move f: Frame)
```

`stage` encodes all records of the batch into one buffer and issues one `Disk.write` at the end of the log. `commit` is `stage` followed by `sync`, so a batch costs one write and one fsync, whatever its size. An empty batch performs no operation. Fields are `priv`, and Blood seals a linear struct literal to its own package and namespace (`privacy_violation`), so tokens cannot be forged.

### Rules for protocol code

**TOK-1.** Collect frames while a batch is open; send them after the commit. A crash-capable call with a token live must handle the failure and consume the token:

```blood
fn persist_then_reply(mut n: RaftNode, move reply: Frame) needs { Disk, Net } fails { Crash } {
    let b = WalBatch.begin()
    b.add(n.hard_state_bytes())
    WalBatch.commit(move b, mut n.wal) catch {
        Crash { node, incarnation } => {
            Frame.discard(move reply)
            fail Crash { node, incarnation }
        }
    }
    Frame.send(move reply)?
}
```

**TOK-2.** State that owns a token is itself linear. `RaftNode` holds an `Option<Lease>` and is declared `linear struct`, so a crash cannot drop a node without going through a function that releases the lease. That function is what `Protocol.on_crash` calls.

**TOK-3.** Cleanup functions (`discard`, `abandon`, `release`) take no services and cannot fail, so they are callable while the node is dead.

### What linearity does and does not give

It guarantees that each path names what happens to each token. It does not guarantee that the choice is right: `StagedBatch.abandon` after replying to a peer compiles, and that is exactly how the planted lost-write bug is written ([RFC-0009](RFC-0009-raft-reference.md#bug-modes)). The monitors catch that class.

Blood's ownership checker is pre-alpha and documented as accepting some unsafe programs. The compile-fail suite pins the refusals this design depends on, so a toolchain upgrade that loses one fails CI.

### Log format

Integers are little-endian. Record header, 20 bytes, then the payload:

| Offset | Type | Field |
|---|---|---|
| 0 | u32 | `crc` |
| 4 | u32 | `len`, payload bytes, at most 65,536 |
| 8 | u32 | `incarnation` of the writer |
| 12 | u64 | `seq`, starting at 0, increasing by 1 |

`crc = crc32c_from(previous record's crc, header[4..20] ++ payload)`, starting from 0. Check value: CRC-32C of `"123456789"` is 3808858755.

```blood
pub struct Wal {
    priv file: FileId, priv end: u64, priv seq: u64,
    priv crc: u32, priv incarnation: u32,
}
pub struct Recovered { wal: Wal, records: Vec<Vec<u8>> }

pub fn Wal.open(file: FileId) -> Recovered needs { Disk } fails { Crash }
```

`Wal.open`:

1. Scan from offset 0. Accept a record if it is complete, `len` is in range, `crc` matches the chain, `seq` is the expected value, and `incarnation` is not lower than the previous record's.
2. Stop at the first record that fails. Everything after it is ignored.
3. Set `incarnation` to one more than the last accepted record's, or 1 for an empty log.
4. Append a boot record (empty payload) with that incarnation, and fsync. Only then return. Boot records are not included in `records`.

### Why an old tail cannot return

Suppose records A and B are pending at a crash; A is torn and B survives. Recovery stops at A. The next incarnation writes C over A. B now follows C on disk and is intact. Two checks reject it: its `crc` was chained from A, and its incarnation is lower than C's. The second check is deterministic, which is why the incarnation is in the header. Because the boot record is synced before any other write, two different incarnations never share a number with different contents.

| ID | Invariant |
|---|---|
| WAL-1 | `Wal.open` returns a prefix of the sequence of records written along the current chain. |
| WAL-2 | That prefix includes every record whose `commit` or `sync` returned success. |
| WAL-3 | A record rejected by one `open` is never returned by a later `open`. |

WAL-2 follows from DISK-1: a new record starts at `end`, so no write after a sync covers synced record bytes.

### Failure modes

| Failure | Response |
|---|---|
| Torn or lost tail | Recovery stops; the tail is overwritten |
| Crash in `Wal.open` before the boot record is synced | The next open repeats the scan. The boot record may or may not be present; either is a valid start. |
| Rolled-back file (rollback fault) | Undetectable from this file alone: the older log is internally valid. Addressed in RFC-0010. |
| CRC collision on a torn record | Probability 2^-32 per torn record. Accepted. Runs are deterministic, so a hit is reproducible. |

## Alternatives Considered

- **`errdefer` guards.** Refused by the compiler, as above.
- **`defer close(move b)`, with commit as a flag.** Compiles, but the cleanup is then implicit and a forgotten commit is silent. That defeats FR4.
- **Batches that write through on `add`.** Each `add` becomes a crash point with the batch live, which forces a `catch` on every call. Buffering in memory leaves one crash-capable call per batch.
- **Per-record CRC without chaining.** Accepts B after C. Rejected.
- **Affine types with a runtime check on drop.** Blood has no drop hook for user types.

## Drawbacks

- The `catch` arm that rebuilds and re-raises `Crash` is verbose.
- A layer has to store linear state in `Option` slots and swap it in and out.

## Migration / Rollout

Lands with `effects` in M2. The record format is internal to a run, so changing it changes `Write` digests and therefore golden hashes.

## Testing Strategy

Compile-fail cases, each asserting the diagnostic code:

| Case | Code |
|---|---|
| Drop a `WalBatch`, `StagedBatch`, `Lease` or `Frame` | `linear_not_consumed` |
| `Net.send(..)?` with a `WalBatch` live | `linear_not_consumed` |
| Discard a batch twice | `use_after_move` |
| `errdefer` discard, then commit | `use_after_move` |
| Drop a struct that owns a `Lease` | `linear_not_consumed` |
| Build a `WalBatch` literal in another namespace | `privacy_violation` |

Runtime cases:

- Crash at each operation of `open` and `commit`, with every fate for each fragment, for logs of up to three records: check WAL-1 to WAL-3.
- The A, B, C scenario above, written out explicitly.
- Property: 10,000 random append, crash and reopen sequences against a list model.

## Open Questions

- **OQ-1: Lean proof of WAL-1 to WAL-3 (Resolved: scheduled for v0.2).** Based on the M1 Lean proof effort without Mathlib (DISK-1 to DISK-3, VEIN-1, VEIN-2, RAFT-1, RAFT-2, and the `VoteAmnesia` counterexample), proving WAL-1 to WAL-3 directly over the byte-level CRC-32C chain, incarnation monotonicity, and sector-fragment disk semantics is estimated at roughly 400 to 600 lines of Lean (primarily framing `Wal.open` over `Disk.applyCrash` and `crc32c` prefix stability). In v0.1.0, WAL-1 to WAL-3 remain justified by the M2 runtime suite in `core/wal_tests.blood` (all 16 fragment fates across 4 crash operations for logs up to three records, the explicit A/B/C torn-record scenario, and 10,000 random append, crash, and reopen sequences) plus 256-run byte-for-byte Lean differential conformance. Decision: keep v0.1.0 unblocked and schedule the Lean proof of WAL-1 to WAL-3 for v0.2.

## References

- PRD section 2 (linear tokens), FR4.
- Blood 0.0.28 guide cards `ownership` and `effects`.
- P. Wadler, "Linear types can change the world!", 1990.
