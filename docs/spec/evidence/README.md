# Feasibility evidence

Small programs that back the claims about Blood and Lean made in the RFCs. They are not part of the product, CI does not build them, and they stay frozen at the versions named here. Delete this directory when `core/` and `spec/` cover the same ground.

Checked on 2026-12-30 with Blood 0.0.28 and Lean 4.37.1 on macOS arm64.

| Path | Claim | Command | Result |
|---|---|---|---|
| `DiskAndVein.lean` | DISK-1 to DISK-3 and VEIN-1 hold; the keyed draw and FNV-1a vectors match | `lean DiskAndVein.lean` | Passes, standard axioms only |
| `interfaces/` | The signatures in RFC-0001, 0005, 0007 and 0008 are valid Blood, in packages with `caps: []` | `blood check` | `ok` |
| `refused/` | The compiler refuses dropped tokens, forged tokens, undeclared crashes, the host clock and `std.Unsafe` | add as a member of `interfaces/workspace.blood`, then `blood check --all-errors` | 9 of 9 definitions refused, each with the expected code |
| `parity/` | A run with injected crashes gives the same results natively and on wasm32, with no imports | `blood run --release spike.cli.main`; build `spike` as a wasm32 `cdylib`; `node run.mjs o.wasm` | Equal on all seeds |

## Measurements

From `parity/`, on an Apple M4 Max, single run, indicative only: 1,000,000 handler calls in 65 ms natively and 115 ms under Node.js 24. The module is 32,787 bytes after `gzip -9`. The handler is trivial, so these are upper bounds for a real protocol.

The wasm module was linked with a substitute Clang and `wasm-ld` from another LLVM distribution, because Apple's Clang lacks the wasm32 backend. CI uses the Ubuntu packages, which this check did not cover.

**RISK: Ubuntu 24.04 wasm32 link step unverified.** The local parity check used a non-Apple LLVM distribution rather than the Ubuntu 24.04 `clang-18` / `lld-18` packages specified for CI. Resolution: validate `blood build --target wasm32-unknown-unknown --emit cdylib` on `ubuntu-24.04` in the M0 CI skeleton job before M2 wasm work begins.

## Findings that changed the design

- Traits cannot declare `needs`, so a protocol under test is a service (RFC-0001).
- `errdefer` cannot guard a token that is moved later, so commit consumes its batch on both paths (RFC-0005).
- `@export` requires an `ffi` entry in the manifest, so exports live in their own package (RFC-0001).
- If both copies of the signing state roll back together, reuse is unavoidable (`both_rolled_back_reuses`), so FR7 needs an assumption (RFC-0010).
