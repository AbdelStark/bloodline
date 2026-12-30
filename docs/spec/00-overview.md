# 00 Overview

## Thesis

Distributed systems fail on rare combinations of reordering, partitions, clock drift and torn writes. Deterministic simulation finds those combinations, but in most languages it demands a custom runtime, interception of system calls, or disciplined dependency injection that nobody checks.

Blood removes most of that cost. Functions declare the services they need, packages declare the host capabilities they may use, and linear types make a forgotten obligation a compile error. bloodline uses these three features to make three claims:

1. **Purity is checked.** Protocol code cannot reach the host clock, filesystem, network or random source. `blood check` refuses it.
2. **Crash paths are checked.** A simulated power loss is a failure raised by the operation it interrupts. If a write batch or a lease is live at that point, code that does not say what happens to it does not compile.
3. **The simulator has a reference.** An executable Lean model produces the same event log, and the safety theorems are about that model.

The combination is the contribution. Blood's own standard library already includes a simulated host, `std.sim`, and a property-testing package, `verify`. They are the right choice for testing programs written against `std.sys`. They do not offer seeds that stay meaningful across targets and releases, faults with stable identities, a formal reference, or a shareable visual replay.

## Users

- **Protocol authors** who want to test consensus or recovery code written in Blood.
- **Library authors** with crash-sensitive or seeded state, `sanguine` (`Vein` over `Disk`) and `bloodtorch` (seeded sampling over `Rng`) documented as the primary integration guides ([RFC-0014](../rfcs/RFC-0014-wasm-module-and-visualizer.md#site)).
- **Learners** who open a link and watch a split-brain happen.

## Goals for v0.1

| ID | Goal | PRD |
|---|---|---|
| G1 | The same seed and config give the same log, disk images and verdict on native and wasm32 | FR1, M2 |
| G2 | Protocol code has no ambient access and no unsafe code | FR2, FR6 |
| G3 | The disk model covers loss, tearing and reordering of unsynced sectors, with synced data proved safe | FR3, FR7 |
| G4 | Dropping a write batch or lease is a compile error | FR4 |
| G5 | Violations stop the run with seed and event index | FR5 |
| G6 | Planted bugs are found and shrunk; the correct Raft passes 100,000 seeds | M3 |
| G7 | The Lean package proves election safety, log matching, fsync durability and index monotonicity | FR7, M1 |
| G8 | Lean and Blood logs are byte-identical on shared and random seeds | FR8 |
| G9 | 50,000 crash schedules without index reuse | M4 |
| G10 | A shared link reproduces a run in the browser | M5 |
| G11 | Benchmarks are reproducible, and the site deploys only after all gates pass | FR9 |

## Non-goals for v0.1

| Non-goal | Reason |
|---|---|
| Production network or storage drivers | PRD scope. `live/` exists to show that protocol code runs unchanged. |
| Byzantine faults | PRD scope |
| Parallel seeds in the browser | PRD scope; the CLI does this |
| Compiling user code in the browser | PRD scope |
| Testing unmodified programs that use `std.sys` | `std.sim` covers it |
| Liveness checking | Safety violations have a finite witness, and liveness needs fairness assumptions about the fault schedule |
| I/O error and disk-full faults | Not in the PRD. The fault table reserves room for them. |
| Membership change, snapshots, log compaction | Not needed to demonstrate the engine |

## Success criteria

v0.1.0 is released when M1 to M5 of PRD section 5 are met, as detailed in [07-testing-strategy](07-testing-strategy.md#requirement-traceability). M4 may be met with the reference VeinState layer if `sanguine` has no release by then (OQ-3).

## The three hardest problems

1. **Three implementations, one behaviour.** Every rounding, ordering and tie-break must be specified. The approach is keyed randomness ([RFC-0002](../rfcs/RFC-0002-keyed-randomness.md)), a normative event loop ([RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md)) and whole-log comparison ([RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md)).
2. **Proving Raft log matching over the executable handlers**, without a library of ready-made lemmas ([RFC-0011](../rfcs/RFC-0011-lean-specification.md)). This is the largest single risk to the M1 date.
3. **A pre-alpha compiler.** Its ownership checker has known gaps, and its releases break compatibility ([RFC-0016](../rfcs/RFC-0016-toolchain-ci-and-release.md)).

## Where this specification may be wrong

- **RISK: bug detection rates.** The default fault profile is an estimate. If the planted bugs are too rare to find, the profile changes ([RFC-0009](../rfcs/RFC-0009-raft-reference.md#testing-strategy)).
- **RISK: throughput.** The targets in [08-performance-budget](08-performance-budget.md) extrapolate from a trivial prototype. They are re-based when the Raft example first runs.
- **RISK: shrink quality.** Fault identity is stable per link and epoch only. If results are large, the first remedy is a retry phase that tries earlier ordinals on the same link.
- **RISK: Lean Raft log-matching proof schedule.** Proving log matching over executable handlers without Mathlib may slip the M1 date. Resolution: M2 engine work proceeds against the executable Lean model while proofs continue in parallel ([09-release-and-versioning](09-release-and-versioning.md#milestones)); if a proof step stalls, factor it through intermediate shadow-log invariants before closing M1.
- **RISK: Blood ownership-checker gaps.** Blood 0.0.28 documents known gaps in its linear/ownership checker ([06-security](06-security.md#threats), T6). Resolution: pin Blood 0.0.28, run the compile-fail suite in CI on every change and compiler upgrade ([RFC-0012](../rfcs/RFC-0012-conformance-and-change-isolation.md#compile-fail-harness)), and block merges on any accepted violation.
