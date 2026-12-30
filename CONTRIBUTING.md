# Contributing

## Workflow

1. Work from an issue. Each issue links to the RFC section it implements.
2. Branch from `main`; keep one issue per pull request.
3. Run local validation before opening a pull request:
   - `blood check && blood lint && blood test`
   - `node scripts/check-links.mjs`
   - `node conformance/gates.mjs`
   - `node conformance/compile_fail.mjs`
   - `node conformance/compare.mjs --engines lean,native --set shared --protocol echo` for engine changes (`--update` regenerates `conformance/golden.tsv` from Lean in `spec-change` PRs)
   - `node conformance/wasm_smoke.mjs` for WebAssembly module changes
4. A change in an accepted decision requires editing its RFC in a `spec-change` pull request. Replacing a decision requires a new RFC, with the old RFC marked `Superseded by RFC-NNNN`.
5. All required checks must pass before merge.

See [docs/spec/09-release-and-versioning.md](docs/spec/09-release-and-versioning.md#contribution-workflow) for versioning, deprecation, and release rules.

## Branch protection and repository security

The `main` branch is protected with the following GitHub settings:

- **Required status checks** (`strict: true`, branch must be up to date before merge): `build-test (ubuntu-24.04)`, `build-test (macos-15)`, `docs`, and `gates` (expanded as later RFC-0016 jobs land).
- **Enforce for administrators**: enabled (`enforce_admins: true`).
- **Pull request approvals**: none while the repository has a single maintainer; required approvals will be enabled once a second maintainer joins.
- **Force pushes and branch deletion**: disabled (`allow_force_pushes: false`, `allow_deletions: false`).
- **Secret scanning and push protection**: enabled.
- **Private vulnerability reporting**: enabled (see [SECURITY.md](SECURITY.md)).

## Change isolation

Per [RFC-0012](docs/rfcs/RFC-0012-conformance-and-change-isolation.md#change-isolation), oracle paths (`spec/**`, `conformance/golden.tsv`, `conformance/seeds.tsv`, `conformance/fixtures/**`, `docs/rfcs/**`) and implementation paths (`core/**`, `examples/**`, `wasm/**`) must not be modified in the same pull request unless a maintainer applies the `spec-change` label and the pull request description states which RFC sentence changed. The `gates` CI job enforces this automatically via `conformance/isolation.mjs` on pull requests (including label updates).

## Error handling rules

Reviewers check every change against [docs/spec/04-error-model.md](docs/spec/04-error-model.md#rules):

- **ERR-1.** `core/` has no I/O errors, because it performs no I/O.
- **ERR-2.** Every error enum is closed, and callers match it in full. `_ => ..` arms on error types are allowed only to re-raise.
- **ERR-3.** Messages name the field, value and allowed range, or the file and cause.
- **ERR-4.** A trap means a bug in bloodline or in the protocol under test, never bad user input. Input reaches typed validation first.
- **ERR-5.** Nothing is retried automatically except downloads in CI.
- **ERR-6.** No component converts a violation into a pass. An aborted, partial or budget-limited result says so in its output.

## Testing rules

Reviewers check every change against [docs/spec/07-testing-strategy.md](docs/spec/07-testing-strategy.md#rules):

- **TEST-1.** A test is deterministic. Random tests take fixed seeds, or print the seed they drew.
- **TEST-2.** A test that expects the absence of a problem has a counterpart showing that it can detect the problem: a planted bug, a mutated input or a broken twin.
- **TEST-3.** A campaign asserts that it reached the interesting states, not only that it found nothing.
- **TEST-4.** A bug found by a campaign becomes a line in `conformance/seeds.tsv` or a unit test before it is fixed.
- **TEST-5.** Expected values come from the RFC, from Lean or from a hand calculation, never from the code under test.

### Adding a compile-fail case

Every compiler refusal that `bloodline` relies on (FR2 capability purity, FR4 linear token consumption, privacy sealing, effect boundaries) has a negative test under `conformance/compile_fail/`:

1. Create `conformance/compile_fail/<name>.blood` starting with the two RFC-0012 directives:
   ```blood
   // expect: linear_not_consumed
   // at: cf.drops_batch
   ```
2. Create the corrected passing twin `conformance/compile_fail/<name>.ok.blood` so the case cannot pass due to an unrelated syntax or type error.
3. Run `node conformance/compile_fail.mjs` and confirm both the refusal and its passing twin succeed.

### Building the WebAssembly module

`blood build bloodline_wasm --target wasm32-unknown-unknown --emit cdylib` requires a Clang with the `wasm32` backend and `wasm-ld` on `PATH`:

- **macOS**: Apple Clang lacks the `wasm32` backend. Install LLVM and LLD via Homebrew (`brew install llvm lld`) and prepend them to `PATH`:
  ```sh
  PATH="/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin:$PATH" \
    blood build bloodline_wasm --target wasm32-unknown-unknown --emit cdylib -o /tmp/bloodline.wasm
  node conformance/wasm_smoke.mjs /tmp/bloodline.wasm
  ```
- **Ubuntu / Debian**: install `clang-18` and `lld-18` and prepend `/usr/lib/llvm-18/bin` to `PATH`:
  ```sh
  sudo apt-get install -y clang-18 lld-18
  PATH="/usr/lib/llvm-18/bin:$PATH" \
    blood build bloodline_wasm --target wasm32-unknown-unknown --emit cdylib -o /tmp/bloodline.wasm
  node conformance/wasm_smoke.mjs /tmp/bloodline.wasm
  ```

### Reproducing a CI failure

The `conformance` and `wasm` jobs append Markdown tables to the GitHub Actions job summary (runs compared per engine, first divergence, and wasm module size vs. the 204,800-byte gzip budget). When `conformance` fails, it also uploads a `conformance-failures` artifact (retained for 14 days) containing:

- `input.json`: the failing `seed`, canonical 107-character `config_b64url`, and copy-pasteable `bloodline replay --chaos <config_b64url> --seed <seed>` command.
- `report.txt`: the exact 0-based `event_index`, differing field, 5 preceding decoded records, and both engines' decoded records.
- `lean.log`, `native.log`, and `wasm.log`: the raw binary event logs produced by each engine.

To reproduce locally, copy the command from `input.json` (or from the job summary) and run:

```sh
blood run bloodline_cli.main -- replay --chaos <config_b64url> --seed <seed> --print
```

The [code of conduct](CODE_OF_CONDUCT.md) applies everywhere in the project.

## Licence

All contributions are accepted under the [MIT License](LICENSE). Every third-party file keeps its notice.
