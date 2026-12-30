# RFC-0004: Crash-consistent disk model

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M1

## Summary

Each node has four flat files. A file has a durable image and an ordered list of pending write fragments, each confined to one 512-byte sector. `fsync` folds the fragments into the durable image. A crash decides the fate of each pending fragment independently: kept, lost, or torn to a prefix. An optional rollback fault models storage that returns an older synced state.

## Motivation

FR3 fixes the contract: bytes written after the last completed fsync may be kept, dropped, reordered at sector granularity, or torn, and bytes committed before it stay intact. FR7 requires a Lean proof of the second half. The model must be rich enough to break real recovery code and small enough to prove things about.

## Goals

- All four outcomes in FR3 are reachable, each with its own fault identity.
- The durability guarantee is a theorem about the same definitions that generate the logs.
- A crash with every disk fault suppressed keeps all pending writes, so shrinking moves towards the benign outcome.

## Non-Goals

- Directories, renames, file creation order, permissions.
- `EIO`, `ENOSPC`, short writes and latent sector corruption.
- Damage to bytes a write did not cover, such as read-modify-write of a whole physical sector.

## Proposed Design

### Types

```blood
pub const SECTOR: u64 = 512
pub const FILE_MAX: u64 = 16_777_216

priv struct Fragment { ordinal: u64, offset: u64, bytes: Vec<u8> }   // within one sector
priv struct File {
    durable: Vec<u8>,
    volatile: Vec<u8>,            // cache: durable with all pending applied
    pending: Vec<Fragment>,       // issue order
    history: Vec<Vec<u8>>,        // last 4 durable images, file 0 only, when rollback is enabled
}
```

### Operations

- `write(file, offset, bytes)`: crash point hook; require `offset + bytes.len() <= FILE_MAX`; split `bytes` at sector boundaries; give each piece the next `fragment_seq` of the node and append it to `pending`; apply it to `volatile`, extending with zeros if needed. Record one `Write`. An empty write records `Write` and creates no fragment.
- `fsync(file)`: crash point hook; if rollback is enabled and `file == 0`, push `durable` onto `history` and keep the last four; set `durable = volatile`; clear `pending`. Record `Fsync`.
- `read(file, offset, len)`: from `volatile`, truncated at end of file.
- `size(file)`: length of `volatile`.

### Crash

For each file in ascending order, and each pending fragment in issue order:

1. If `fires(SectorLose(node, ordinal), disk_lose_ppm)`: record `Fault` and discard the fragment.
2. Otherwise, if its length is at least 2 and `fires(SectorTear(node, ordinal), disk_tear_ppm)`: record `Fault` and apply only the first `1 + below(draw(id,1), len - 1)` bytes.
3. Otherwise apply it whole.

Then clear `pending` and set `volatile = durable`.

Because fates are independent, a later write can survive while an earlier one is lost. That is sector-granularity reordering as a recovery routine sees it. Two surviving fragments that overlap are applied in issue order: a page cache holds one current version of each page, so an older version of the same bytes does not overwrite a newer one.

A lost or torn fragment that would have extended the file leaves it shorter. If a later fragment survives, the hole reads as zeros.

### Rollback

If `rollback_ppm > 0` and `history` of file 0 is not empty and `fires(Rollback(node, incarnation), rollback_ppm)`: `depth = 1 + below(draw(id,1), 4)`; replace the durable image of file 0 with the entry `min(depth, history.len())` from the end; set `volatile = durable`; clear `history`; record `Fault`.

Rollback breaks the promise of fsync. It exists for the VeinState harness, where storage restored from a snapshot is the threat ([RFC-0010](RFC-0010-vein-recovery.md)). It is off by default, it affects only file 0, and `Config.validate` refuses it for Raft.

### Lean model and theorems

The Lean definitions follow the same structure, with the fate of each fragment supplied by a function so that the theorems quantify over every fault schedule. The three statements below are proved in [`docs/spec/evidence/DiskAndVein.lean`](../spec/evidence/DiskAndVein.lean), using only the standard axioms.

```lean
structure Fragment where
  offset : Nat
  bytes : List UInt8
def Fragment.covers (f : Fragment) (i : Nat) : Prop :=
  f.offset ≤ i ∧ i < f.offset + f.bytes.length
inductive Fate | keep | lose | tear (prefixLen : Nat)

structure File where
  durable : List UInt8
  pending : List Fragment

/-- DISK-1: a crash never changes a byte that no unsynced write covers. -/
theorem crash_preserves_synced (s : File) (fate : Nat → Fate) (i : Nat)
    (h : ∀ f ∈ s.pending, ¬ f.covers i) :
    byteAt (s.crash fate).durable i = byteAt s.durable i

/-- DISK-2: immediately after fsync, a crash loses nothing. -/
theorem crash_after_fsync (s : File) (fate : Nat → Fate) :
    (s.fsync.crash fate).durable = s.volatile
```

The third bounds what a covered byte can become:

```lean
/-- DISK-3: a covered byte holds its durable value or a value some pending fragment wrote there. -/
theorem crash_byte_origin (s : File) (fate : Nat → Fate) (i : Nat) :
    byteAt (s.crash fate).durable i = byteAt s.durable i ∨
    ∃ f ∈ s.pending, f.covers i ∧
      byteAt (s.crash fate).durable i = f.bytes.getD (i - f.offset) 0
```

### Precise reading of FR3

"Bytes committed before `Disk.fsync` must remain intact" holds for bytes that no later unsynced write covers. A protocol that overwrites synced bytes in place and crashes before the next fsync can lose the old value. DISK-1 says exactly this. The write-ahead log in [RFC-0005](RFC-0005-linear-tokens-and-wal.md) avoids overwriting live records for this reason.

### Failure modes

| Failure | Response |
|---|---|
| Write past `FILE_MAX` | `requires_violation` trap: a harness or protocol bug |
| Crash during a multi-sector write | Not a separate case. The write is pending in full, and its fragments are resolved one by one. |
| Crash during `fsync` | Equivalent to a crash just before it, where some fragments may have been kept |

## Alternatives Considered

- **Reuse `std.sim.SimDisk`.** Rejected in [RFC-0001](RFC-0001-effect-boundary.md#alternatives-considered).
- **All-or-nothing loss of unsynced data.** Easy to prove, and misses the bugs that matter: torn records and holes.
- **Permuting overlapping writes to one sector.** Admits states a page cache does not produce, and reports false bugs in correct protocols.
- **4,096-byte sectors.** Matches current drives. 512 bytes gives finer tearing, and any protocol correct at 512 is correct at 4,096 under this model, because the outcomes at 4,096 are a subset.

## Drawbacks

- No I/O errors, although mishandled fsync errors are a known source of real data loss.
- Keeping `volatile` as a copy doubles memory per file. In exchange, reads are a plain slice.

## Migration / Rollout

The Lean model lands in M1 and the Blood model in M2. New fault types take new kinds from the reserved range in RFC-0002.

## Testing Strategy

- Unit: a 1,300-byte write at offset 500 gives fragments of 12, 512, 512 and 264 bytes.
- Exhaustive: three fragments, all 27 combinations of keep, lose and tear at one byte, compared with a naive reference in the test.
- Property, 10,000 random operation sequences: DISK-1, DISK-2 and DISK-3 as executable checks.
- Holes: lose the first of two extending fragments; the gap reads as zeros and the size covers the second.
- Rollback: depth beyond the history clamps; files 1 to 3 never change.
- Differential against Lean on disk-only traces.

## Open Questions

None.

## References

- PRD section 2 (`Disk` effect), FR3, FR7.
- T. Pillai et al., "All File Systems Are Not Created Equal", OSDI 2014.
- A. Rebello et al., "Can Applications Recover from fsync Failures?", USENIX ATC 2020.
