# Implementation Tracker, 2026-12-31

Generated from the spec corpus committed in [#1](https://github.com/AbdelStark/bloodline/pull/1). Every implementable unit of work in the spec is filed below. Each issue is independently shippable once its dependencies are closed; cross-issue dependencies are noted inline.

85 implementation issues and 11 tracking issues. At v0.1.0, 84 implementation issues are closed and [#65](https://github.com/AbdelStark/bloodline/issues/65) remains blocked on a tagged `sanguine` release.

**Priority.** p0: blocks a core claim (goals G1 to G8 in [00-overview](../spec/00-overview.md#goals-for-v01)) or a later milestone. p1: needed for v0.1.0, with little depending on it. p2: can slip.

**Effort**, for one experienced contributor: s up to one day, m two to four days, l one to two weeks. The Lean proofs are the least certain estimates.

## Milestone: v0.1 M0: Foundation

Workspace, CI, licence and contributor documents. Exit: a pull request with a deliberate failure is blocked.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#2](https://github.com/AbdelStark/bloodline/issues/2) | core: create the Blood workspace with capability-restricted packages | core | p0 | s | 0016, 0001 | - | closed |
| [#3](https://github.com/AbdelStark/bloodline/issues/3) | ci: add build, test and link-check workflow on Linux and macOS | ci | p0 | m | 0016 | #2 | closed |
| [#4](https://github.com/AbdelStark/bloodline/issues/4) | docs: add README, licence, contribution, security and changelog files | docs | p1 | s | 0016 | - | closed |
| [#5](https://github.com/AbdelStark/bloodline/issues/5) | conformance: implement the source gates | conformance | p0 | m | 0012 | #2, #3 | closed |
| [#6](https://github.com/AbdelStark/bloodline/issues/6) | conformance: enforce that oracle and implementation change separately | conformance | p1 | s | 0012 | #5 | closed |
| [#7](https://github.com/AbdelStark/bloodline/issues/7) | ci: enable branch protection and private vulnerability reporting | ci | p1 | s | 0016 | #3, #4 | closed |

## Milestone: v0.1 M1: Lean specification

Executable Lean model, proofs of fsync durability, election safety, log matching and index monotonicity, and the trace emitter.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#8](https://github.com/AbdelStark/bloodline/issues/8) | spec: create the Lean package with axiom audit | spec | p0 | s | 0011 | #3 | closed |
| [#9](https://github.com/AbdelStark/bloodline/issues/9) | spec: model encoding helpers and keyed randomness | spec | p0 | s | 0011, 0002, 0005 | #8 | closed |
| [#10](https://github.com/AbdelStark/bloodline/issues/10) | spec: model the config codec, bounds and profiles | spec | p0 | m | 0011, 0006, 0003 | #9 | closed |
| [#11](https://github.com/AbdelStark/bloodline/issues/11) | spec: model the event log encoder and trace hash | spec | p0 | s | 0011, 0006 | #10 | closed |
| [#12](https://github.com/AbdelStark/bloodline/issues/12) | spec: model the disk and prove DISK-1 to DISK-3 | spec | p0 | m | 0011, 0004 | #9 | closed |
| [#13](https://github.com/AbdelStark/bloodline/issues/13) | spec: model the write-ahead log format | spec | p0 | m | 0011, 0005 | #12 | closed |
| [#14](https://github.com/AbdelStark/bloodline/issues/14) | spec: model the scheduler, network, clocks and fault engine | spec | p0 | l | 0011, 0003 | #10, #11, #12 | closed |
| [#15](https://github.com/AbdelStark/bloodline/issues/15) | spec: model the online monitors | spec | p0 | m | 0011, 0007 | #14 | closed |
| [#16](https://github.com/AbdelStark/bloodline/issues/16) | spec: model the Raft handlers | spec | p0 | l | 0011, 0009 | #13, #14, #15 | closed |
| [#17](https://github.com/AbdelStark/bloodline/issues/17) | spec: model Vein recovery and prove VEIN-1 and VEIN-2 | spec | p0 | m | 0011, 0010 | #13, #14, #15 | closed |
| [#18](https://github.com/AbdelStark/bloodline/issues/18) | spec: define the Raft transition system and its structural lemmas | spec | p0 | m | 0011 | #16 | closed |
| [#19](https://github.com/AbdelStark/bloodline/issues/19) | spec: prove Raft election safety | spec | p0 | l | 0011 | #18 | closed |
| [#20](https://github.com/AbdelStark/bloodline/issues/20) | spec: prove Raft log matching | spec | p0 | l | 0011 | #19 | closed |
| [#21](https://github.com/AbdelStark/bloodline/issues/21) | spec: prove that the vote bug yields two leaders | spec | p1 | s | 0011, 0009 | #18 | closed |
| [#22](https://github.com/AbdelStark/bloodline/issues/22) | spec: build the trace emitter | spec | p0 | m | 0011 | #14 | closed |
| [#23](https://github.com/AbdelStark/bloodline/issues/23) | conformance: create the shared seed set and golden table | conformance | p0 | m | 0012 | #16, #17, #22 | closed |
| [#24](https://github.com/AbdelStark/bloodline/issues/24) | ci: add the release workflow with checksums and provenance | ci | p1 | m | 0016 | #3, #4 | closed |

## Milestone: v0.1 M2: Engine

Effects, simulator, linear tokens, wasm module and conformance. Exit: native and wasm32 logs are bit-exact; unconsumed tokens fail to compile.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#25](https://github.com/AbdelStark/bloodline/issues/25) | effects: define services, base types and the Protocol interface | effects | p0 | s | 0001, 0007 | #2 | closed |
| [#26](https://github.com/AbdelStark/bloodline/issues/26) | effects: implement the linear crash tokens | effects | p0 | m | 0005 | #25 | closed |
| [#27](https://github.com/AbdelStark/bloodline/issues/27) | sim: implement keyed randomness and the fault filter | sim | p0 | s | 0002 | #2 | closed |
| [#28](https://github.com/AbdelStark/bloodline/issues/28) | sim: implement the config codec, bounds and profiles | sim | p0 | m | 0006, 0003 | #2, #10 | closed |
| [#29](https://github.com/AbdelStark/bloodline/issues/29) | sim: implement the event log writer, reader and trace hash | sim | p0 | m | 0006 | #11, #28 | closed |
| [#30](https://github.com/AbdelStark/bloodline/issues/30) | sim: implement the crash-consistent disk | sim | p0 | m | 0004 | #27, #29 | closed |
| [#31](https://github.com/AbdelStark/bloodline/issues/31) | sim: implement the event loop and the run entry point | sim | p0 | l | 0003 | #25, #27, #29 | closed |
| [#32](https://github.com/AbdelStark/bloodline/issues/32) | sim: implement crash points, crash and restart | sim | p0 | m | 0003, 0001 | #30, #31 | closed |
| [#33](https://github.com/AbdelStark/bloodline/issues/33) | effects: implement write-ahead log commit and recovery | effects | p0 | m | 0005 | #26, #30, #32 | closed |
| [#34](https://github.com/AbdelStark/bloodline/issues/34) | sim: implement the simulated network | sim | p0 | m | 0003 | #31 | closed |
| [#35](https://github.com/AbdelStark/bloodline/issues/35) | sim: implement node clocks, timers and random streams | sim | p0 | m | 0003, 0002 | #31 | closed |
| [#36](https://github.com/AbdelStark/bloodline/issues/36) | examples: implement the Echo workload and run_protocol | examples | p0 | s | 0012, 0003 | #31, #32, #34, #35 | closed |
| [#37](https://github.com/AbdelStark/bloodline/issues/37) | sim: add determinism and metamorphic tests | sim | p0 | m | 0003, 0002 | #32, #34, #35, #36 | closed |
| [#38](https://github.com/AbdelStark/bloodline/issues/38) | check: define the Monitor service and halt on violation | check | p0 | s | 0007 | #31 | closed |
| [#39](https://github.com/AbdelStark/bloodline/issues/39) | conformance: build the compile-fail harness and cases | conformance | p0 | m | 0012, 0005, 0001 | #5, #26 | closed |
| [#40](https://github.com/AbdelStark/bloodline/issues/40) | cli: implement config options, exit codes and error reporting | cli | p0 | m | 0013 | #28 | closed |
| [#41](https://github.com/AbdelStark/bloodline/issues/41) | cli: implement replay with log export and record printing | cli | p0 | m | 0013 | #36, #40 | closed |
| [#42](https://github.com/AbdelStark/bloodline/issues/42) | conformance: compare Lean and native logs byte for byte | conformance | p0 | m | 0012 | #23, #36, #38, #41 | closed |
| [#43](https://github.com/AbdelStark/bloodline/issues/43) | wasm: export the simulation as a freestanding module | wasm | p0 | m | 0014, 0015 | #28, #36 | closed |
| [#44](https://github.com/AbdelStark/bloodline/issues/44) | conformance: add the wasm engine and the macOS golden check | conformance | p0 | s | 0012 | #42, #43 | closed |
| [#45](https://github.com/AbdelStark/bloodline/issues/45) | conformance: add random differential testing | conformance | p1 | m | 0012 | #44 | closed |
| [#46](https://github.com/AbdelStark/bloodline/issues/46) | cli: implement run with deterministic parallel seeds | cli | p0 | m | 0013 | #36, #38, #40 | closed |
| [#94](https://github.com/AbdelStark/bloodline/issues/94) | sim: verify log completeness, determinism and redaction rules | sim | p0 | s | 0006, 0003 | #32, #34, #35, #36 | closed |
| [#95](https://github.com/AbdelStark/bloodline/issues/95) | ci: add job summaries and failure artifacts to pull request jobs | ci | p1 | s | 0016, 0012 | #44 | closed |

## Milestone: v0.1 M3: Detection

Raft, monitors and shrinker. Exit: planted bugs are caught and shrunk; 100,000 seeds pass per configuration.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#47](https://github.com/AbdelStark/bloodline/issues/47) | check: implement the election, log and commit monitors | check | p0 | m | 0007 | #15, #38 | closed |
| [#48](https://github.com/AbdelStark/bloodline/issues/48) | check: implement the stale-read and ordering monitors | check | p0 | s | 0007 | #47 | closed |
| [#49](https://github.com/AbdelStark/bloodline/issues/49) | examples: implement Raft state, codecs and recovery | examples | p0 | m | 0009 | #33, #36 | closed |
| [#50](https://github.com/AbdelStark/bloodline/issues/50) | examples: implement Raft elections and vote withholding | examples | p0 | m | 0009 | #49 | closed |
| [#51](https://github.com/AbdelStark/bloodline/issues/51) | examples: implement Raft replication, commit and key-value state | examples | p0 | l | 0009 | #47, #50 | closed |
| [#52](https://github.com/AbdelStark/bloodline/issues/52) | examples: implement Raft leases and local reads | examples | p1 | m | 0009, 0005 | #48, #51 | closed |
| [#53](https://github.com/AbdelStark/bloodline/issues/53) | check: cross-validate the linearizability argument | check | p2 | m | 0007 | #48, #52 | closed |
| [#54](https://github.com/AbdelStark/bloodline/issues/54) | examples: add the two Raft bug modes and golden failing seeds | examples | p0 | m | 0009 | #46, #51 | closed |
| [#55](https://github.com/AbdelStark/bloodline/issues/55) | conformance: enable the Raft runs of the shared set | conformance | p0 | s | 0012, 0009 | #44, #52, #54 | closed |
| [#56](https://github.com/AbdelStark/bloodline/issues/56) | shrink: implement the four-phase shrinker | shrink | p0 | m | 0008 | #27, #38 | closed |
| [#57](https://github.com/AbdelStark/bloodline/issues/57) | cli: add shrink and plan replay | cli | p0 | m | 0008, 0013 | #41, #56 | closed |
| [#58](https://github.com/AbdelStark/bloodline/issues/58) | shrink: measure shrink quality and settle the thresholds | shrink | p1 | s | 0008 | #54, #56 | closed |
| [#59](https://github.com/AbdelStark/bloodline/issues/59) | ci: add safety and nightly campaigns with vacuity checks | ci | p0 | m | 0016, 0009, 0012 | #45, #52, #54, #55, #57 | closed |
| [#60](https://github.com/AbdelStark/bloodline/issues/60) | live: add loopback adapters and the smoke test | live | p1 | m | 0001 | #51 | closed |
| [#61](https://github.com/AbdelStark/bloodline/issues/61) | spec: decide whether to prove the write-ahead log in Lean | spec | p2 | s | 0005, 0011 | #20, #33 | closed |
| [#96](https://github.com/AbdelStark/bloodline/issues/96) | cli: verify the error taxonomy end to end | cli | p0 | m | 0013, 0008 | #46, #57 | closed |
| [#97](https://github.com/AbdelStark/bloodline/issues/97) | spec: prove Raft leader completeness | spec | p2 | l | 0011 | #20 | closed |

## Milestone: v0.1 M4: Vein recovery

Exit: 50,000 crash schedules without index reuse, byte-identical to the Lean model.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#62](https://github.com/AbdelStark/bloodline/issues/62) | examples: implement the Vein reference layer and harness | examples | p1 | m | 0010 | #33, #36 | closed |
| [#63](https://github.com/AbdelStark/bloodline/issues/63) | check: detect index reuse and add the Vein bug mode | check | p1 | s | 0007, 0010 | #56, #62 | closed |
| [#64](https://github.com/AbdelStark/bloodline/issues/64) | ci: run the Vein campaign and conformance runs | ci | p1 | s | 0010, 0012, 0016 | #59, #63 | closed |
| [#65](https://github.com/AbdelStark/bloodline/issues/65) | examples: connect sanguine behind the Vein interface | examples | p1 | m | 0010 | #64 | blocked |

## Milestone: v0.1 M5: Publication

Benchmarks, guides, visualizer, site deployment and v0.1.0.

| # | Title | Area | Priority | Effort | RFC | Depends on | Status |
|---|-------|------|----------|--------|-----|------------|--------|
| [#66](https://github.com/AbdelStark/bloodline/issues/66) | bench: implement workloads, runner and result document | bench | p1 | m | 0015 | #43, #52, #58, #63 | closed |
| [#67](https://github.com/AbdelStark/bloodline/issues/67) | bench: compare against a baseline and report regressions | bench | p1 | s | 0015 | #66 | closed |
| [#68](https://github.com/AbdelStark/bloodline/issues/68) | bench: rebase the performance budget and meet its floors | bench | p1 | m | 0015 | #66 | closed |
| [#69](https://github.com/AbdelStark/bloodline/issues/69) | site: create the static build, landing page and content policy | site | p1 | m | 0014 | #4 | closed |
| [#70](https://github.com/AbdelStark/bloodline/issues/70) | site: implement log, config and link codecs in JavaScript | site | p1 | m | 0014, 0006 | #23 | closed |
| [#71](https://github.com/AbdelStark/bloodline/issues/71) | site: run the module in a Web Worker | site | p1 | m | 0014 | #43, #70 | closed |
| [#72](https://github.com/AbdelStark/bloodline/issues/72) | site: derive cluster state from the log with snapshots | site | p1 | m | 0014 | #70 | closed |
| [#73](https://github.com/AbdelStark/bloodline/issues/73) | site: draw topology, timeline and record table | site | p1 | l | 0014 | #71, #72 | closed |
| [#74](https://github.com/AbdelStark/bloodline/issues/74) | site: add chaos controls, bug toggle and share links | site | p1 | m | 0014, 0006 | #73 | closed |
| [#75](https://github.com/AbdelStark/bloodline/issues/75) | site: harden and test the handling of untrusted links | site | p1 | s | 0014, 0006 | #74 | closed |
| [#76](https://github.com/AbdelStark/bloodline/issues/76) | site: add browser and accessibility tests | site | p1 | m | 0014 | #74 | closed |
| [#77](https://github.com/AbdelStark/bloodline/issues/77) | site: publish benchmark charts and proof status from CI | site | p1 | s | 0014, 0015 | #66, #69 | closed |
| [#78](https://github.com/AbdelStark/bloodline/issues/78) | ci: deploy the site after all gates pass | ci | p1 | s | 0016, 0014 | #59, #75, #76 | closed |
| [#79](https://github.com/AbdelStark/bloodline/issues/79) | site: keep a module per released config version | site | p2 | s | 0006, 0014 | #24, #71 | closed |
| [#80](https://github.com/AbdelStark/bloodline/issues/80) | docs: write the getting-started and protocol-author guides | docs | p1 | m | 0014, 0001 | #57, #60, #69 | closed |
| [#81](https://github.com/AbdelStark/bloodline/issues/81) | docs: write the fault, shrinking, Lean and integration guides | docs | p1 | m | 0014, 0011 | #20, #58, #64, #69 | closed |
| [#82](https://github.com/AbdelStark/bloodline/issues/82) | docs: release v0.1.0 | docs | p1 | s | 0016 | #6, #7, #21, #24, #37, #39, #53, #61, #67, #68, #77, #78, #79, #80, #81, #94, #95, #96 | closed |

## Tracking Issues

- [#83](https://github.com/AbdelStark/bloodline/issues/83) [Tracking] Toolchain, CI and release
- [#84](https://github.com/AbdelStark/bloodline/issues/84) [Tracking] Effect boundary, linear tokens and live adapters
- [#85](https://github.com/AbdelStark/bloodline/issues/85) [Tracking] Simulation engine
- [#86](https://github.com/AbdelStark/bloodline/issues/86) [Tracking] Online monitors
- [#87](https://github.com/AbdelStark/bloodline/issues/87) [Tracking] Command line and shrinker
- [#88](https://github.com/AbdelStark/bloodline/issues/88) [Tracking] Raft reference protocol
- [#89](https://github.com/AbdelStark/bloodline/issues/89) [Tracking] Vein recovery
- [#90](https://github.com/AbdelStark/bloodline/issues/90) [Tracking] Lean specification and proofs
- [#91](https://github.com/AbdelStark/bloodline/issues/91) [Tracking] Conformance and change isolation
- [#92](https://github.com/AbdelStark/bloodline/issues/92) [Tracking] Wasm module, site and guides
- [#93](https://github.com/AbdelStark/bloodline/issues/93) [Tracking] Benchmarks

## Cross-Cutting Dependencies

- [#2](https://github.com/AbdelStark/bloodline/issues/2) blocks [#25](https://github.com/AbdelStark/bloodline/issues/25) because every Blood package needs the workspace and its capability settings.
- [#14](https://github.com/AbdelStark/bloodline/issues/14) blocks [#16](https://github.com/AbdelStark/bloodline/issues/16) because the handlers return operations that the engine model interprets.
- [#10](https://github.com/AbdelStark/bloodline/issues/10) blocks [#28](https://github.com/AbdelStark/bloodline/issues/28) because both codecs are tested on fixtures the Lean side produces.
- [#23](https://github.com/AbdelStark/bloodline/issues/23) blocks [#42](https://github.com/AbdelStark/bloodline/issues/42) because the golden table is the oracle for the Blood engine.
- [#36](https://github.com/AbdelStark/bloodline/issues/36) blocks [#42](https://github.com/AbdelStark/bloodline/issues/42) because M2 conformance runs on the Echo workload, before Raft exists.
- [#32](https://github.com/AbdelStark/bloodline/issues/32) blocks [#33](https://github.com/AbdelStark/bloodline/issues/33) because recovery is tested by crashing at every operation.
- [#33](https://github.com/AbdelStark/bloodline/issues/33) blocks [#49](https://github.com/AbdelStark/bloodline/issues/49) because Raft persists through the log.
- [#33](https://github.com/AbdelStark/bloodline/issues/33) blocks [#62](https://github.com/AbdelStark/bloodline/issues/62) because Vein persists through the log, and needs nothing from Raft.
- [#47](https://github.com/AbdelStark/bloodline/issues/47) blocks [#51](https://github.com/AbdelStark/bloodline/issues/51) because replication is tested against the monitors.
- [#54](https://github.com/AbdelStark/bloodline/issues/54) blocks [#58](https://github.com/AbdelStark/bloodline/issues/58) because shrink thresholds are measured on the planted bugs.
- [#43](https://github.com/AbdelStark/bloodline/issues/43) blocks [#71](https://github.com/AbdelStark/bloodline/issues/71) because the page runs the same module that conformance checks.
- [#59](https://github.com/AbdelStark/bloodline/issues/59) blocks [#78](https://github.com/AbdelStark/bloodline/issues/78) because the site is published only after all gates pass.
- [#65](https://github.com/AbdelStark/bloodline/issues/65) waits for a tagged `sanguine` release with `VeinState`, outside this repository. No other issue depends on it.

## Order of work

1. M0, then the executable Lean model: [#8](https://github.com/AbdelStark/bloodline/issues/8) to [#17](https://github.com/AbdelStark/bloodline/issues/17) without the Raft proofs.
2. In parallel from there: the Raft proofs [#18](https://github.com/AbdelStark/bloodline/issues/18), [#19](https://github.com/AbdelStark/bloodline/issues/19), [#20](https://github.com/AbdelStark/bloodline/issues/20), and the M2 engine.
3. M3 and M4 after M2. M4 needs only the log, the monitors and the shrinker.
4. M5. The site build and the JavaScript codecs can start as soon as the fixtures exist.

## Open questions

| ID | Issue |
|---|---|
| OQ-1 write-ahead log proofs | [#61](https://github.com/AbdelStark/bloodline/issues/61) (resolved: scheduled for v0.2) |
| OQ-2 shrink thresholds | [#58](https://github.com/AbdelStark/bloodline/issues/58) (resolved) |
| OQ-3 `sanguine` storage interface | [#65](https://github.com/AbdelStark/bloodline/issues/65) (carried over past v0.1.0) |

## Spec items without an issue

Everything else in the spec is covered by an issue above. These items have none, for the reason given.

| Item | Reason |
|---|---|
| Non-goals in [00-overview](../spec/00-overview.md#non-goals-for-v01) and in each RFC | Excluded from v0.1 by decision |
| Lean proofs of WAL-1 to WAL-3 | Undecided (OQ-1). [#61](https://github.com/AbdelStark/bloodline/issues/61) makes the decision and files the work if it is accepted. The properties are tested in [#33](https://github.com/AbdelStark/bloodline/issues/33). |
| ERR-1, ERR-5, TEST-1, TEST-4, TEST-5 | Rules for reviewers, not units of work. They apply to every pull request, and `CONTRIBUTING.md` ([#4](https://github.com/AbdelStark/bloodline/issues/4)) lists them. |
| DET-3, no `usize`-dependent values | No source gate can detect it. The native and wasm32 comparison in [#44](https://github.com/AbdelStark/bloodline/issues/44) exposes a violation, because the two targets differ in word size. |
| DET-5, one thread per run | A constraint on [#31](https://github.com/AbdelStark/bloodline/issues/31), not separate work |
| RED-3, no key material in the Vein harness | A constraint on [#62](https://github.com/AbdelStark/bloodline/issues/62), whose scope excludes signing |
| T3, a malicious upstream release that we adopt | Accepted residual risk. Pins and checksums are in [#3](https://github.com/AbdelStark/bloodline/issues/3) and [#24](https://github.com/AbdelStark/bloodline/issues/24). |

## Do these issues add up to v0.1.0?

Yes, for the PRD as amended by the differences listed in [SPEC.md](../../SPEC.md#differences-from-the-prd). [#82](https://github.com/AbdelStark/bloodline/issues/82) closes the set and checks each row of the requirement traceability table. It does not wait for:

- [#65](https://github.com/AbdelStark/bloodline/issues/65): without it, v0.1.0 shows index recovery on the reference implementation only, and the release notes must say so.
- [#97](https://github.com/AbdelStark/bloodline/issues/97): stretch work that the PRD did not require, proved and merged before v0.1.0.
