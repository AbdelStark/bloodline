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
| FR1 seed determinism | Conformance native and wasm; `replay` double run; `DiskImage` records |
| FR2 effect purity | `caps: []`; G-AMBIENT; compile-fail cases |
| FR3 disk semantics | Exhaustive fate test; DISK-1 to 3; conformance |
| FR4 linear cleanup | Compile-fail table in [RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md#testing-strategy) |
| FR5 online monitors | [RFC-0007](../rfcs/RFC-0007-online-monitors.md#testing-strategy) unit tests; planted bugs; custom monitor test |
| FR6 no unsafe | G-UNSAFE; `caps` |
| FR7 proofs | `lake build`; axiom audit |
| FR8 parity and isolation | Conformance with Lean; isolation check |
| FR9 benchmarks and deployment | Schema test; size gate; job dependencies |
| M1 | `spec` job; emitter determinism test |
| M2 | Conformance on the Echo runs of the shared set, native and wasm against Lean; compile-fail suite |
| M3 | Planted bugs caught at golden seeds and shrunk within the settled thresholds in [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md#open-questions); 100,000 seeds per Raft configuration |
| M4 | 50,000 Vein seeds; conformance on Vein seeds |
| M5 | Browser test on golden links; benchmark document published; deployment after gates |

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
