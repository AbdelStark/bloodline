# The Lean 4 specification

bloodline maintains an executable reference model in Lean 4 (`spec/`, pinned to Lean 4.37.1). The model defines the simulator event loop, crash-consistent disk, safety monitors, binary event log, and reference protocols (`echo`, `raft`, `vein`).

A theorem is always about the Lean model. Never read or claim that the Blood engine itself is proven.

## What is proved about the model

The `spec` CI job builds the Lean package and runs `conformance/audit-lean.mjs` over `spec/Bloodline/Audit.lean`. All 23 audited theorems must use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms:

| Area | Theorems | Property proved about the model |
|---|---|---|
| Disk | `crash_preserves_synced`, `crash_after_fsync`, `crash_byte_origin` (and keyed variants) | A crash never alters bytes covered by no unsynced write (`DISK-1..3`) |
| Vein | `recover_no_reuse`, `vein_issued_strictly_increasing`, `vein_no_reuse`, `both_rolled_back_reuses` | Vein never reuses an index through crashes or single-copy rollback, and fails when both copies roll back (`VEIN-1..2`) |
| Raft | `election_safety`, `election_safety_history`, `log_matching`, `leader_completeness`, `majority_intersection`, `voteAmnesia_yields_two_leaders` | Correct Raft (up to 8 nodes) elects at most one leader per term, preserves log matching, and preserves committed entries on every leader of the same or a higher term; `VoteAmnesia` has a proven two-leader counterexample (`RAFT-1..3`) |
| Codec and RNG | `Config.decode_encode`, `Random.below_lt` | Config round-trip injectivity and bounded RNG draws |

## What is assumed

Formal proofs hold within explicit boundaries:

1. Soundness of the Lean 4.37.1 kernel and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. The discrete-event model and crash semantics accurately represent the failure classes of interest (`RFC-0004`, `RFC-0011`).
3. Raft election safety is proved for the model's quorum and hard-state persistence rules (no disk rollback on Raft, up to 8 nodes).
4. Correctness of the Blood compiler, LLVM backend, and host operating system when executing the native or WebAssembly engine.

## Bridging the model and the Blood engine

Because the Lean model is executable, CI checks the Blood native and WebAssembly engines against it by differential execution rather than proof:

```sh
cd spec && lake build
cd ..
node conformance/compare.mjs --engines lean,native,wasm --set shared
```

Every run in the 256-run shared set (`conformance/golden.tsv`) plus 1,500 randomized differential runs across Echo, Raft, and Vein must produce byte-for-byte identical binary event logs and trace hashes across Lean, Blood native, and Blood WebAssembly.

Run the axiom audit locally with:

```sh
node conformance/audit-lean.mjs
```

See [RFC-0011](../rfcs/RFC-0011-lean-specification.md) and [RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md) for the full specification and isolation rules.
