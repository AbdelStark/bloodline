# The Lean specification

`spec/` holds the simulator as a Lean 4 program: random keys, event loop, disk, write-ahead log, monitors and three protocols. It has two uses. It produces the reference logs, and it is the subject of the proofs.

## What is proven

| Theorem | In words |
|---|---|
| `crash_preserves_synced` | A crash never changes a byte that no unsynced write covers |
| `crash_after_fsync` | Directly after a sync, a crash loses nothing |
| `crash_byte_origin` | After a crash, each byte is the old one or one that a pending write put there. Nothing is invented |
| `vein_issued_strictly_increasing` | The Vein protocol issues positions in increasing order |
| `vein_no_reuse` | Vein never issues a position twice |
| `election_safety` | In any reachable state of the correct Raft, two leaders of the same term are the same node |
| `log_matching` | If two logs hold an entry of the same term at the same position, they are equal up to that position |

A script checks which axioms each proof uses, and the CI refuses `sorry`.

## What the proofs assume

- **They are about the model.** The Blood engine will be connected to it by comparing whole logs, and that is testing.
- **`election_safety` and `log_matching` are about Raft without the planted bugs**, and about clusters of up to eight nodes.
- **`vein_no_reuse` needs an anchor.** Vein keeps two copies of its counter. The theorem assumes that at most one of them is ever rolled back or lost. If both go back to the same earlier point, no protocol can notice, and a second theorem, `both_rolled_back_reuses`, shows that reuse then happens.
- **The lease argument of Raft is tested and not proven.**

[RFC-0011](../../docs/rfcs/RFC-0011-lean-specification.md) has the statements, and [RFC-0010](../../docs/rfcs/RFC-0010-vein-recovery.md) explains the anchor.

## Still open

A committed entry in Raft stays in the log of every later leader. The monitor checks this in each run, and there is no proof of it. The [implementation tracker](../../docs/roadmap/IMPLEMENTATION.md) lists the proofs that come next.
