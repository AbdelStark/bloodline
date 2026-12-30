# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries that change golden hashes or require a newer pinned Blood compiler state so first.

## [Unreleased]

### Added

- Release workflow (`.github/workflows/release.yml`) triggered on `v*` tags (with `workflow_dispatch` dry-run support), verifying the tag against `core/package.blood`, generating `SHA256SUMS`, attaching SLSA build provenance attestations, and publishing pre-releases (`v0.1.0-m1`..`v0.1.0-m5`) and final releases.
- Lean 4.37.1 executable specification, proofs (`DISK-1..3`, `VEIN-1..2`, `RAFT-1..2`, `VoteAmnesia` counterexample), trace emitter (`bloodline-spec`), 256-run shared seed set (`conformance/seeds.tsv`), and golden oracle table (`conformance/golden.tsv`).
- Website with a landing page that shows recorded runs of the Lean model, and guides, published from `main`.
- Capability-restricted Blood 0.0.28 workspace (`core`, `examples`, `wasm`, `live`, `cli`, `bench`).
- GitHub Actions CI workflow (`build-test` on Linux x86-64 and macOS arm64, `docs` offline link and anchor checker).
- Repository governance documents (`README.md`, `LICENSE`, `CONTRIBUTING.md`, `SECURITY.md`, `CHANGELOG.md`, `CODEOWNERS`, issue and pull request templates).
