# RFC-0010: VeinState crash-recovery harness

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M4

## Summary

Stateful hash-based signing must never use a one-time index twice. This RFC defines the recovery protocol that the harness exercises: two independently stored copies of a high-water mark, synced before an index is released, and a permanent switch to stateless signing when the copies disagree. It states the storage assumption without which the property cannot hold, and defines how the `sanguine` library plugs in.

## Motivation

PRD section 2 asks for a harness around `sanguine`'s `VeinState` effect that verifies fallback to stateless SHRINCS signing when the persisted index is lost or torn. FR7 asks for a proof that recovery "never emits a previously used stateful signing index after any disk tear or rollback". M4 requires 50,000 schedules without reuse.

As of 2026-12-30 the `sanguine` repository contains a product description and no code. The harness is therefore specified against an interface, with a reference implementation in this repository.

## Goals

- No index is issued twice under any crash, loss, tear, or rollback of one copy.
- Any doubt leads to stateless mode, never to a guess.
- `sanguine` can replace the reference implementation without changes to the simulator.

## Non-Goals

- Signing. The harness issues indices, not signatures, and holds no key material.
- Detecting the rollback of all storage at once. The next section shows that no protocol can.

## Proposed Design

### The assumption

If every copy of the state can be rolled back to the same earlier point, the node's storage is bit-for-bit what it was at that point. Any deterministic recovery then does what it did before, and issues the same index again. FR7 taken literally is unprovable. The property needs one copy that an adversary's rollback does not reach.

> **ASM-ANCHOR.** Over the lifetime of a key, at most one of the two copies is ever rolled back or lost.

In deployments the anchor would be a separate device, a monotonic counter or a remote witness. In the simulator, the `Rollback` fault only affects file 0.

### Storage

- File 0, *state*: a write-ahead log of `HighWater{ hw: u64 }` and `Retired` records.
- File 1, *anchor*: the same format.

`hw` is one more than the highest index that may have been released.

### Interface

```blood
namespace bloodline_examples.vein

@derive(Copy, Eq, Show) pub enum Permit { Stateful { index: u64 }, Stateless }

/// The contract the harness drives.
pub service Vein {
    /// Recovers or provisions. Called once per boot, before `next`.
    fn open(node: NodeId) fails { Crash }
    /// Returns an index this node never returned before, or `Stateless`.
    fn next(node: NodeId) -> Permit fails { Crash }
    /// Discards in-memory state after a crash.
    fn forget(node: NodeId)
}

pub layer ReferenceVein(bug: VeinBug, capacity: u64): Vein needs { Disk } { .. }
pub layer VeinHarness(): Protocol needs { Vein, Probe } { .. }
```

`VeinHarness` maps each request to one `next(node)`, forwards `on_crash` to `forget`, and emits `IndexIssued` or `StatelessSigned`. The number of nodes may be 1 to 8; nodes are independent signers, and the harness keeps one `Vein` state per node. `IndexReused` is evaluated per node.

### Issue

With mode `Stateful(n)`:

1. If `n == capacity`, retire and return `Stateless`.
2. Commit `HighWater{n+1}` to state.
3. Commit `HighWater{n+1}` to anchor.
4. Set the mode to `Stateful(n+1)`; return `Stateful{n}`.

Retiring commits `Retired` to both files.

### Recovery

Let `s` and `a` be the last `HighWater` in state and anchor, if any.

| State | Anchor | Mode | Reason |
|---|---|---|---|
| no records | no records | provision: `HighWater{0}` to both, `Stateful(0)` | Nothing was ever issued, since issuing requires both copies |
| `Retired` in either | | `Stateless` | Sticky |
| `s` | `a`, `s == a` | `Stateful(s)` | Clean |
| `s` | `a`, `s == a + 1` | `Stateful(s)` | Crash between steps 2 and 3. Index `a` may be skipped, never reused. |
| `s` | `a`, `s < a` | retire, `Stateless` | State was rolled back |
| `s` | `a`, `s > a + 1` | retire, `Stateless` | Anchor was rolled back |
| one missing | | retire, `Stateless` | Lost copy, or a crash during provisioning |

A rollback of the anchor by exactly one step looks like the crash window, and is safe, because the state copy is then the true high-water mark. A crash during provisioning costs the stateful capability of a fresh key. It is accepted because it favours safety.

Boot records are ignored when deciding whether a file has records. "No records" means an empty list from `Wal.open`.

### Theorem

Proved in [`docs/spec/evidence/DiskAndVein.lean`](../spec/evidence/DiskAndVein.lean):

```lean
inductive Mode | stateful (next : Nat) | stateless
def recover : Option Nat → Option Nat → Mode
  | some s, some a => if s = a ∨ s = a + 1 then .stateful s else .stateless
  | _, _ => .stateless

/-- VEIN-1 -/
theorem recover_no_reuse (trueS trueA s a issued n : Nat)
    (hi : issued < trueA)                                  -- released only after both syncs
    (ho : trueS = trueA ∨ trueS = trueA + 1)               -- write order
    (hr : (s = trueS ∧ a ≤ trueA) ∨ (a = trueA ∧ s ≤ trueS))   -- ASM-ANCHOR
    (h : recover (some s) (some a) = .stateful n) : issued < n
```

VEIN-2 lifts this to runs: for every sequence of issue, crash, and single-copy rollback steps starting from provisioning, the issued indices are strictly increasing. A third lemma, `both_rolled_back_reuses`, exhibits reuse when `hr` is dropped, which documents that the assumption is necessary.

### Bug mode

`IssueBeforeSync` emits the permit after `stage`, before `sync`. A crash that loses the staged record reissues the index and is caught as `IndexReused`.

### Connecting sanguine

`sanguine` is to provide a layer that implements `Vein` over its `VeinState` service, in a package `examples/vein_sanguine` that depends on a tagged release. The harness, monitors and seeds do not change. Two properties of the reference are requirements on that layer: storage goes only through `bloodline.Disk`, and state and anchor use files 0 and 1. If its recovery policy is stricter than the table above, for example stateless after any unclean restart, the harness still passes. Its logs then differ from the Lean reference, and byte equality applies only to the reference layer.

### Failure modes

| Failure | Response |
|---|---|
| Torn record in either file | `Wal.open` drops the unsynced tail. The index was never released. |
| Capacity reached | Retire |
| Rollback during a crash window | Covered by VEIN-1 |
| Both copies rolled back | Outside ASM-ANCHOR. Not simulated, not detected. |

## Alternatives Considered

- **One copy with a checksum.** Handles tears and not rollback, since an older log is valid.
- **Stateless after every restart.** Trivially safe and simple, and makes the stateful path nearly useless for a service that restarts. Remains available to `sanguine` as a stricter policy.
- **Reserve indices in batches**, as deployed stateful schemes often do. Fewer syncs, and skips indices on restart. An optimisation that adds nothing to the test.
- **Wait for sanguine.** Blocks M4 on another project. Rejected.

## Drawbacks

- Two fsyncs per signature.
- Until `sanguine` ships, M4 demonstrates the harness and the protocol, not the integration.

## Migration / Rollout

The Lean model lands in M1 and the reference layer in M4. The `sanguine` layer is a separate issue, blocked on a tagged release.

## Testing Strategy

- One test per row of the recovery table, plus the anchor-by-one case.
- Crash at every operation of `open` and `next`, with every fragment fate, for the first three indices.
- 50,000 seeds with crash 50%, lose 50%, tear 30%, rollback 20%: no `IndexReused`; at least 1,000 runs that end stateless and 1,000 that recover in stateful mode.
- `IssueBeforeSync` is caught and shrunk to at most 3 faults.
- Byte equality with Lean on the shared Vein seeds.

## Open Questions

- **OQ-3: sanguine availability.** Does `sanguine` accept `bloodline.Disk` as the storage service under `VeinState`? Owner: AbdelStark, who maintains both projects. Resolution: when `sanguine` tags its first release with `VeinState`, and before v0.1.0 of this project. If there is no release by then, v0.1.0 ships with the reference layer and says so in the release notes.

## References

- PRD section 2 (showcase targets), FR5, FR7, M4.
- D. McGrew et al., "State Management for Hash-Based Signatures", SSR 2016.
- NIST SP 800-208, on state handling for stateful hash-based signatures.
