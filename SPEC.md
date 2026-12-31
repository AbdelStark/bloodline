# bloodline specification

Version: v0.1.0, 2026-12-31. Status: released.

bloodline is a deterministic simulation testing engine for distributed protocols written in Blood. A protocol runs unchanged against a simulated network, disk, clock and random source, or against live ones. One 64-bit seed and an 80-byte configuration determine every message delay, partition, crash and torn write, so a failure found once can be replayed exactly, shrunk to a few faults, and opened in a browser from a link. A Lean 4 model of the same engine produces the same event log byte for byte, and proves the safety properties the engine relies on.

v0.1 is for finding bugs, checking protocols and teaching. It is not for production clusters.

This file is the entry point. [PRD.md](PRD.md) states intent, `docs/spec/` states requirements and contracts, and `docs/rfcs/` states decisions. If they disagree, RFCs take precedence over the spec sections, and those over the PRD. The deliberate differences from the PRD are listed [below](#differences-from-the-prd).

## Specification sections

| Section | Content |
|---|---|
| [00 Overview](docs/spec/00-overview.md) | Thesis, goals, non-goals, success criteria |
| [01 Architecture](docs/spec/01-architecture.md) | Modules, boundaries, data flow |
| [02 Public API](docs/spec/02-public-api.md) | Library, CLI, wasm and file format surface |
| [03 Data model](docs/spec/03-data-model.md) | Types, invariants, schema versions |
| [04 Error model](docs/spec/04-error-model.md) | Error taxonomy and responses |
| [05 Observability](docs/spec/05-observability.md) | Event log, diagnostics, redaction |
| [06 Security](docs/spec/06-security.md) | Threat model, trust boundaries, supply chain |
| [07 Testing strategy](docs/spec/07-testing-strategy.md) | Test layers, requirement traceability |
| [08 Performance budget](docs/spec/08-performance-budget.md) | Targets and how they are measured |
| [09 Release and versioning](docs/spec/09-release-and-versioning.md) | Milestones, versions, contribution workflow |
| [10 Glossary](docs/spec/10-glossary.md) | Terms |

## RFC index

| RFC | Decision | Milestone |
|---|---|---|
| [0001](docs/rfcs/RFC-0001-effect-boundary.md) | Five services; protocols are event handlers; purity through package capabilities | M2 |
| [0002](docs/rfcs/RFC-0002-keyed-randomness.md) | Each random decision is a function of seed and identifier | M1 |
| [0003](docs/rfcs/RFC-0003-scheduler-and-fault-engine.md) | Normative event loop and fault semantics | M2 |
| [0004](docs/rfcs/RFC-0004-crash-consistent-disk.md) | Sector fragments with independent fates | M1 |
| [0005](docs/rfcs/RFC-0005-linear-tokens-and-wal.md) | Linear tokens; chained write-ahead log | M2 |
| [0006](docs/rfcs/RFC-0006-event-log-and-config-codec.md) | 32-byte records, 80-byte config, share links | M1 |
| [0007](docs/rfcs/RFC-0007-online-monitors.md) | Monitors over the event stream | M3 |
| [0008](docs/rfcs/RFC-0008-trace-shrinker.md) | Delta debugging over fault identities | M3 |
| [0009](docs/rfcs/RFC-0009-raft-reference.md) | Raft with leases and two planted bugs | M3 |
| [0010](docs/rfcs/RFC-0010-vein-recovery.md) | Two-copy index state; stateless on doubt | M4 |
| [0011](docs/rfcs/RFC-0011-lean-specification.md) | Executable Lean model with proofs, no Mathlib | M1 |
| [0012](docs/rfcs/RFC-0012-conformance-and-change-isolation.md) | Byte comparison, compile-fail harness, isolation rule | M2 |
| [0013](docs/rfcs/RFC-0013-command-line.md) | `run`, `replay`, `shrink` and exit codes | M3 |
| [0014](docs/rfcs/RFC-0014-wasm-module-and-visualizer.md) | Stateless wasm module; log-driven visualizer | M5 |
| [0015](docs/rfcs/RFC-0015-benchmarks.md) | Workloads, metrics, result schema | M5 |
| [0016](docs/rfcs/RFC-0016-toolchain-ci-and-release.md) | Exact pins, CI gates, release | M0 |

## Differences from the PRD

| ID | PRD | Specification | Reason |
|---|---|---|---|
| DEV-1 | Effect rows, `/ {Net, Disk, Clock, Rng}`, and algebraic effect handlers | `needs { .. }`, services and layers | Blood 0.0.28 has no effect rows and no resumable handlers. |
| DEV-2 | `Net` offers message send and receive | Send is an operation; receive is the callback `on_message` | A blocking receive cannot work on wasm32, which has no fibers |
| DEV-3 | Four effects | A fifth, `Probe` | Monitors need protocol facts; it has no effect on behaviour |
| DEV-4 | No `std.Unsafe` or C FFI (FR6) | Holds for all packages. `wasm/` still carries an `ffi` symbol list. | Blood requires one for `@export`. No C code is linked. |
| DEV-5 | VeinState recovery never reuses an index after any rollback (FR7) | Holds if at most one of two copies rolls back | False otherwise; a counterexample is in [RFC-0010](docs/rfcs/RFC-0010-vein-recovery.md#the-assumption) |
| DEV-6 | Harness exercises `sanguine`'s VeinState | Reference implementation first, `sanguine` as a separate layer | `sanguine` has no code yet |
| DEV-7 | Modules `effects`, `sim`, `check`, `shrink` | Namespaces in one package, `core/` | They share one capability set, which is what a package boundary expresses |
| DEV-8 | "Bytes committed before fsync must remain intact" (FR3) | Unless a later unsynced write covers them | Otherwise overwriting in place would be impossible |

## Open questions

| ID | Question | Owner | Resolution |
|---|---|---|---|
| OQ-1 | Prove the write-ahead log properties in Lean? | AbdelStark | Resolved: scheduled for v0.2; v0.1.0 relies on exhaustive WAL tests and differential conformance ([RFC-0005](docs/rfcs/RFC-0005-linear-tokens-and-wal.md#open-questions)) |
| OQ-2 | Shrink thresholds for the planted bugs | AbdelStark | Resolved: at most 20 faults (`AckBeforeFsync`) and 64 faults (`VoteAmnesia`) within 2,000 runs at the golden seeds ([RFC-0008](docs/rfcs/RFC-0008-trace-shrinker.md#open-questions)) |
| OQ-3 | Will `sanguine` accept `bloodline.Disk` under `VeinState`? | AbdelStark | Carried over ([#65](https://github.com/AbdelStark/bloodline/issues/65)): v0.1.0 ships with `ReferenceVein` while waiting for `sanguine`'s first tagged Blood 0.0.28 `VeinState` release ([RFC-0010](docs/rfcs/RFC-0010-vein-recovery.md#open-questions)) |

## Implementation tracker

[docs/roadmap/IMPLEMENTATION.md](docs/roadmap/IMPLEMENTATION.md) lists every issue by milestone.
