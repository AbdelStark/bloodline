# 07 Testing strategy

## Layers

| Layer | Question it answers | Tool | Where |
|---|---|---|---|
| Proof | Is the model safe? | Lean | `spec/Bloodline/Proofs` |
| Compile-fail | Does the compiler still refuse what we rely on it to refuse? | `compile_fail.mjs` | `conformance/compile_fail` |
| Source gates | Is anything forbidden present? | `gates.mjs` | `conformance` |
| Unit | Does each rule do what its RFC says? | `blood test` | `*_tests.blood` beside the code |
| Exhaustive | Does it hold at every crash point and for every fragment fate? | `blood test` | effects, disk, wal, vein |
| Property | Does it hold on random inputs? | `blood test --seeds`, `verify` | codecs, disk, wal, draw |
| Conformance | Do three implementations agree byte for byte? | `compare.mjs` | `conformance` |
| Safety campaign | Does the correct protocol survive many seeds? | `bloodline run` | CI `safety`, `nightly` |
| Detection | Are planted bugs found and shrunk? | `bloodline run`, `shrink` | CI `safety` |
| Browser | Does a link reproduce a run? | headless browsers | `site` |

There is no coverage percentage target. Each rule in an RFC has a test, and the reviewer checks that against the RFC's testing section.

## Rules

- **TEST-1.** A test is deterministic. Random tests take fixed seeds, or print the seed they drew.
- **TEST-2.** A test that expects the absence of a problem has a counterpart showing that it can detect the problem: a planted bug, a mutated input or a broken twin.
- **TEST-3.** A campaign asserts that it reached the interesting states, not only that it found nothing.
- **TEST-4.** A bug found by a campaign becomes a line in `conformance/seeds.tsv` or a unit test before it is fixed.
- **TEST-5.** Expected values come from the RFC, from Lean or from a hand calculation, never from the code under test.

## Requirement traceability

| Requirement | Verified by |
|---|---|
| FR1 seed determinism | [conformance/compare.mjs](../../conformance/compare.mjs) (native and wasm); `replay` double run; `DiskImage` records in [examples/determinism_tests.blood](../../examples/determinism_tests.blood) |
| FR2 effect purity | `caps: []` in [core/package.blood](../../core/package.blood), [examples/package.blood](../../examples/package.blood), [wasm/package.blood](../../wasm/package.blood); G-AMBIENT in [conformance/gates.mjs](../../conformance/gates.mjs); [conformance/compile_fail.mjs](../../conformance/compile_fail.mjs) |
| FR3 disk semantics | Exhaustive fate tests in [core/sim/disk_tests.blood](../../core/sim/disk_tests.blood); DISK-1 to DISK-3 in [spec/Bloodline/Proofs/Disk.lean](../../spec/Bloodline/Proofs/Disk.lean); [conformance/compare.mjs](../../conformance/compare.mjs) |
| FR4 linear cleanup | Compile-fail suite in [conformance/compile_fail.mjs](../../conformance/compile_fail.mjs) matching [RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md#testing-strategy) |
| FR5 online monitors | Unit tests in [core/check/monitor_tests.blood](../../core/check/monitor_tests.blood) matching [RFC-0007](../rfcs/RFC-0007-online-monitors.md#testing-strategy); planted bugs in [examples/raft_tests.blood](../../examples/raft_tests.blood) and [examples/vein_tests.blood](../../examples/vein_tests.blood); custom monitor test |
| FR6 no unsafe | G-UNSAFE in [conformance/gates.mjs](../../conformance/gates.mjs); `caps: []` manifests |
| FR7 proofs | `lake build` and [conformance/audit-lean.mjs](../../conformance/audit-lean.mjs) over [spec/Bloodline/Audit.lean](../../spec/Bloodline/Audit.lean) (23 theorems, standard axioms only) |
| FR8 parity and isolation | [conformance/compare.mjs](../../conformance/compare.mjs) against Lean; [conformance/isolation.mjs](../../conformance/isolation.mjs) in [.github/workflows/ci.yml](../../.github/workflows/ci.yml) |
| FR9 benchmarks and deployment | [bench/bench.test.mjs](../../bench/bench.test.mjs), [bench/baseline.json](../../bench/baseline.json), [site/build.test.mjs](../../site/build.test.mjs), and deploy gate in [conformance/gates.test.mjs](../../conformance/gates.test.mjs) |
| M1 | `spec` job in [.github/workflows/ci.yml](../../.github/workflows/ci.yml); [conformance/audit-lean.mjs](../../conformance/audit-lean.mjs); [conformance/golden.tsv](../../conformance/golden.tsv) |
| M2 | [conformance/compare.mjs](../../conformance/compare.mjs) on Echo runs (native and wasm against Lean); [conformance/compile_fail.mjs](../../conformance/compile_fail.mjs) |
| M3 | Planted bugs caught at golden seeds and shrunk within the settled thresholds in [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md#open-questions) ([examples/raft_tests.blood](../../examples/raft_tests.blood)); safety campaigns in [.github/workflows/ci.yml](../../.github/workflows/ci.yml) and [.github/workflows/nightly.yml](../../.github/workflows/nightly.yml) |
| M4 | Vein safety campaign in [.github/workflows/ci.yml](../../.github/workflows/ci.yml) and [.github/workflows/nightly.yml](../../.github/workflows/nightly.yml); Vein runs in [conformance/golden.tsv](../../conformance/golden.tsv) |
| M5 | [site/browser.spec.mjs](../../site/browser.spec.mjs) in Chromium and Firefox; [site/security.test.mjs](../../site/security.test.mjs); [bench/baseline.json](../../bench/baseline.json); `deploy` job in [.github/workflows/ci.yml](../../.github/workflows/ci.yml) |

A *Raft configuration* is one of 3 nodes `default`, 3 nodes `storm`, 5 nodes `default`, 5 nodes `storm`. Each seed runs 20,000 events.

## Budgets

| Set | Limit |
|---|---|
| Local `blood test` | 60 s on a laptop |
| Pull-request checks | 15 min for the slowest job |
| Nightly | 3 h |

If a limit is exceeded, move cases to nightly. Do not lower seed counts named in the acceptance criteria.

## What is not tested

- Behaviour under an unpinned toolchain.
- Real disks and networks, beyond the live smoke test.
- Correctness of the Blood compiler, except where conformance across two backends and Lean would expose it.
