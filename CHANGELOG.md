# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries that change golden hashes or require a newer pinned Blood compiler state so first.

## [Unreleased]

### Added

- README section on adding the library to a package with `blood pkg add`. The command needs `--name bloodline`, because Blood 0.0.28 cannot take the name from the directory `core`.

### Fixed

- The release publish job checks out the tagged commit before `gh release create --generate-notes`. Without that checkout the job failed because `gh` had no git repository.

## [0.1.0] - 2026-12-31

### Changed

- The site status copy names v0.1.0. The landing page, footer, status page, and start page no longer describe the project as unreleased or list the visualizer, benchmark charts, and guides as future work.

### Added

- Deterministic simulation engine in Blood 0.0.28 (`core/`, `caps: []`) with keyed randomness, discrete-event scheduler, simulated network, crash-consistent disk, linear crash tokens, chained write-ahead log, online safety monitors, and four-phase trace shrinker.
- Reference protocols (`examples/`, `caps: []`): Echo, Raft with leases and two planted bugs (`VoteAmnesia`, `AckBeforeFsync`), and `ReferenceVein` with planted bug (`IssueBeforeSync`).
- Live loopback transport and disk smoke test (`live/`).
- Command-line tool (`cli/`): `run` (deterministic parallel seed campaigns), `replay` (log export, record printing, plan replay, `--chaos`), and `shrink`.
- Freestanding WebAssembly module (`wasm/`) and static website (`site/`) with interactive `/play/` visualizer, Web Worker runner, shareable chaos links, live `/benchmarks/` charts and proof status, and user guides (`docs/guide/`).
- Lean 4.37.1 executable specification (`spec/`), 23 audited theorems (`DISK-1..3`, `VEIN-1..2`, `RAFT-1..3`, `VoteAmnesia` counterexample, codec and RNG lemmas, standard axioms only), trace emitter (`bloodline-spec`), 256-run shared seed set (`conformance/seeds.tsv`), golden oracle table (`conformance/golden.tsv`), compile-fail suite, and byte-exact differential conformance across Lean, Blood native, and Blood wasm32.
- Benchmarks (`bench/`) with versioned `bloodline.bench/1` schema, baseline comparison, and performance budget gates.
- GitHub Actions CI, nightly safety campaigns, and release workflow (`.github/workflows/release.yml`) with `SHA256SUMS` and SLSA provenance attestations.

### Known limits

- bloodline is a testing and teaching tool. Do not use it or its reference protocols in production clusters or to protect real data or keys.
- Formal proofs apply to the Lean 4 model, not the Blood engine itself. Conformance between the model and the Blood engines is checked by differential execution.
- Vein recovery in v0.1.0 exercises `ReferenceVein` only. Connecting `sanguine`'s `VeinState` behind the Vein interface is tracked in issue #65 and waits for `sanguine`'s first tagged Blood 0.0.28 release.
- Lean proofs of the byte-level write-ahead log properties (`WAL-1..3`, OQ-1) are scheduled for v0.2; v0.1.0 relies on exhaustive WAL tests and differential conformance.
