# RFC-0011: Lean specification and proofs

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M1

## Summary

`spec/` is a Lean 4 package with two roles. It is an executable model of the simulator, disk, Raft and Vein protocols that emits the same bytes as the Blood engine. It also proves the safety theorems of FR7 about those same definitions. It has no dependencies beyond the Lean toolchain.

## Motivation

FR7 lists the theorems, FR8 requires byte-for-byte agreement between Lean and Blood logs, and M1 requires a build without `sorry`. A model proved correct but never executed says little about the implementation. A model executed but not proved is only a second implementation. Sharing definitions between the two roles gives each some weight.

## Goals

- `lake build` succeeds with no `sorry`, no added axioms and no `native_decide`.
- The functions that the theorems mention are the functions the emitter runs.
- A clean build in CI takes under 10 minutes.

## Non-Goals

- Verifying Blood source or compiled code.
- Liveness.
- Proofs about the scheduler's fault distribution, the write-ahead log (OQ-1), leases, or the shrinker.

## Proposed Design

### Layout

```
spec/
  lean-toolchain                 leanprover/lean4:v4.37.1
  lakefile.toml                  no dependencies
  Bloodline/
    Bits.lean                    little-endian encoding, FNV-1a, CRC-32C
    Random.lean                  RFC-0002, with #guard on the test vectors
    Config.lean                  RFC-0006 codec, RFC-0003 bounds
    Log.lean                     record type and encoder
    Disk.lean                    RFC-0004 definitions
    Wal.lean                     RFC-0005 format
    Engine.lean                  RFC-0003 main loop, generic in the protocol
    Monitor.lean                 RFC-0007
    Raft/Step.lean               RFC-0009 handlers
    Vein/Step.lean               RFC-0010
    Proofs/Disk.lean             DISK-1..3
    Proofs/Raft/*.lean           RAFT-1..3
    Proofs/Vein.lean             VEIN-1..2
    Audit.lean                   #print axioms for every named theorem
  Main.lean                      the emitter
```

### Protocol as a pure step function

In Lean a handler returns the operations it performs as data, in order:

```lean
inductive Op
  | commit  (file : FileId) (records : List Record)     -- write, then fsync
  | stage   (file : FileId) (records : List Record)     -- write only; used by bug modes
  | send    (to : NodeId) (payload : List UInt8)
  | setTimer (timer : TimerId) (delay : Nat)
  | cancelTimer (timer : TimerId)
  | observe (o : Observation)

def Raft.handle (cfg : Raft.Params) (s : NodeState) (now : Nat) (rand : Nat → Nat) :
    Raft.Input → NodeState × List Op
```

Recovery is an input too: `Input.boot records`, where the engine supplies the records that `Wal.open` returned.

`Engine.lean` interprets the operations against the disk and network models one at a time and applies the crash countdown at each visible one: every `Write`, `Fsync` and `Send`. The Blood code performs the same operations directly. The correspondence between the two is checked by comparing logs, not proved.

For Raft, lemma `handle_shape` states that with `bug = none` the list has at most one `commit`, no `stage`, and no `send` before the `commit`. The transition system below relies on it.

### Raft theorems

The proof uses a transition system over the same `handle`:

```lean
structure Cluster where
  nodes    : NodeId → NodeState
  stable   : NodeId → Persistent       -- replay of synced records
  sent     : Set Message               -- every message ever sent; never shrinks

inductive Step : Cluster → Cluster → Prop
  | input   : any node handles a timer, a request, or any message in `sent` addressed to it
  | crash   : any node restarts from `stable`, losing volatile state
  | partial : a node handles an input, its records become stable, a prefix of its
              sends is added to `sent`, and then it crashes
  | torn    : a node handles an input, a proper prefix of its records becomes stable,
              nothing is sent, and it crashes
```

Drops need no rule, since a message in `sent` may never be handled. Duplication and reordering are covered because any message in `sent` may be handled any number of times, in any order. Partitions are a pattern of drops. `rand` and `now` are universally quantified, so clocks and timeouts are arbitrary. Theorems hold for `bug = none` and any cluster size.

```lean
def Reachable (c : Cluster) : Prop := ∃ c₀, Initial c₀ ∧ ReflTransGen Step c₀ c

/-- RAFT-1: election safety. -/
theorem election_safety (h : Reachable c) (i j : NodeId)
    (hi : (c.nodes i).role = .leader) (hj : (c.nodes j).role = .leader)
    (ht : (c.nodes i).term = (c.nodes j).term) : i = j

/-- RAFT-2: log matching. -/
theorem log_matching (h : Reachable c) (i j : NodeId) (k : Nat)
    (ht : termAt (c.nodes i).log k = some t) (hu : termAt (c.nodes j).log k = some t) :
    (c.nodes i).log.take k = (c.nodes j).log.take k

/-- RAFT-3: leader completeness. -/
theorem leader_completeness (hn : n.toNat ≤ 8) (h : Reachable n .none c)
    (i lid : NodeId) (k : Nat) (e : LogEntry)
    (hk : 1 ≤ k) (hcomm : k ≤ (c.nodes i).commit.toNat)
    (hent : logEntryAt (c.nodes i).log k = some e)
    (hlid : (c.nodes lid).role = .leader)
    (hterm : (c.nodes i).term ≤ (c.nodes lid).term) :
    logEntryAt (c.nodes lid).log k = some e
```

`ReflTransGen` is defined locally, since it is a Mathlib name and there is no Mathlib dependency.

RAFT-1 as stated covers simultaneous leaders. The stronger form, that no two nodes are ever elected in one term over a whole run, needs a history variable recording elections. That form is `election_safety_history`, and it is what the `TwoLeaders` monitor checks. Both are required for M1.

**RAFT-3** (`leader_completeness`) is proved in `spec/Bloodline/Proofs/Raft/LeaderCompleteness.lean` and audited in `spec/Bloodline/Audit.lean`. It is the property behind `CommittedEntryLost`: once any node commits entry `e` at 1-based index `k` in term `t`, every leader in term `t` or higher holds `e` at index `k`.

Proof outline for RAFT-1. Define `votes c t v` as the candidate that node `v` voted for in term `t`, read from the set of granted `VoteReply` messages and self-votes. Invariants: (a) a node's stable term never decreases; (b) for each `v` and `t`, at most one candidate has a vote; (c) a leader of term `t` has votes from a majority. Two majorities intersect, which gives the result. Intersection of majorities is proved by counting over `List.range n`.

Proof outline for RAFT-2. Follows from RAFT-1 history form, plus: leaders only append; each `AppendEntries` in `sent` is a slice of its leader's log at the time of sending; acceptance requires the previous entry to match.

Proof outline for RAFT-3. Follows from RAFT-1, RAFT-2, and strong induction on leader terms. A committed entry at `k` is backed by a majority of replicas holding an entry `e_c` of term `t_c` at `k_c ≥ k`. Any leader elected in a later term `t > t_c` holds a majority of up-to-date votes; majority intersection yields a voter `v` that replicated `e_c` in term `t_c`, so either `v` still held `e_c` when voting (and the up-to-date check forces the candidate log to contain `e_c`) or `v` was overwritten by an intermediate leader `t'' ∈ (t_c, t)` that already held `e_c` by the induction hypothesis.

### What the proofs assume

| ID | Assumption | Backed by |
|---|---|---|
| ASM-WAL | After a crash, the stable records are a prefix of those written, and include every batch whose commit returned | WAL-1, WAL-2 by test in v0.1.0; Lean proof scheduled for v0.2 (OQ-1) |
| ASM-CORRESPOND | Blood's Raft performs the effects that Lean's `handle` returns | Differential logs (RFC-0012) |
| ASM-ANCHOR | At most one Vein copy is rolled back | Stated assumption (RFC-0010) |
| ASM-LEAN | Lean's kernel and compiler are correct | Accepted |

The disk can keep the first of two records in a batch and lose the second, so a batch is not atomic. The `torn` rule accounts for that. No frame of the batch has been sent at that point, so the node has at most adopted a term or dropped a conflicting suffix without telling anyone.

### Emitter

```
lake exe bloodline-spec trace --seed U64 --config BASE64URL --out FILE [--only IDS]
lake exe bloodline-spec batch --list FILE --out-dir DIR
```

Exit status 0 on success, including runs that end in a violation; 2 on invalid input. `batch` avoids process start-up cost in differential runs.

### Discipline

- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. CI parses the output of `Audit.lean` and fails on any other name, which catches `sorry` too, since it appears as `sorryAx`.
- `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` and `extern` are rejected by a source check in `spec/`.
- `partial` is not used in anything a theorem mentions. The engine loop recurses on remaining steps, so it is total.

### Failure modes

| Failure | Response |
|---|---|
| Lean emitter and Blood differ | CI fails with the first differing record. Neither side is presumed right; this set of RFCs decides. |
| Toolchain upgrade breaks a proof | The pin holds until a dedicated pull request fixes it |
| RAFT-2 takes longer than planned | M1 stays open. M2 and M3 depend only on the executable model, so they can proceed. |

## Alternatives Considered

- **Mathlib.** Useful for finite sets and closures. Rejected: it dominates build time and ties upgrades to its release schedule, for a few dozen lemmas that are easy to prove locally.
- **TLA+ with a model checker.** Quick to write and finds design errors early. Rejected because the PRD requires Lean proofs and an executable trace emitter, and because checking is bounded.
- **Port Verdi Raft.** The reference verified Raft, in Coq, far larger because it proves linearizability. Its invariants inform the outlines above.
- **A separate abstract Raft for proofs.** Easier to prove things about. Rejected because the emitter would then run unproved code.

## Drawbacks

- Proving over the executable handler carries details such as leases and hints that an abstract model would leave out.
- Two implementations of every algorithm have to be maintained.

## Migration / Rollout

M1, before any Blood engine code. `spec/` is then read-only for ordinary changes (RFC-0012).

## Testing Strategy

- `#guard` for the RFC-0002 vectors, the FNV-1a and CRC-32C check values, and the config fixture.
- `Audit.lean` lists every theorem ID in this RFC. CI compares the list with the IDs in `docs/spec/`.
- Negative check: with `bug = VoteAmnesia`, a concrete cluster trace with two leaders in one term is given as a proved example, so the model is not vacuous.
- The emitter run twice on 100 seeds gives equal bytes.

## Open Questions

- **OQ-1 (Resolved: scheduled for v0.2)**, shared with [RFC-0005](RFC-0005-linear-tokens-and-wal.md#open-questions): proving WAL-1 to WAL-3 over the byte-level CRC-32C chain and crash disk model is estimated at 400 to 600 lines of Lean without Mathlib and is scheduled for v0.2; v0.1.0 relies on the exhaustive M2 WAL test suite and differential conformance.

## References

- FR7, FR8, M1.
- D. Woos et al., "Planning for Change in a Formal Verification of the Raft Consensus Protocol", CPP 2016.
- L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.
