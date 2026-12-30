# 06 Security

## Scope

bloodline is a development tool and a static web page. It has no accounts, no server and no secrets of its own. v0.1 must not be used in production clusters, and its reference protocols must not be used to protect real data or keys.

## Assets

| Asset | Why it matters |
|---|---|
| Correctness of verdicts | A false "pass" leads users to trust broken code |
| Visitors' browsers | The page runs inputs from links made by strangers |
| Release artifacts and the published site | Users execute them |
| Contributors' machines and CI | They build code from pull requests |

## Trust boundaries

| Boundary | Untrusted side | Control |
|---|---|---|
| URL to page | `seed`, `chaos` | Strict decoder, bounds, event cap, no HTML insertion |
| Page to wasm module | config bytes | Validated again inside the module; the module has no imports |
| CLI arguments and plan files | user or third party | Typed parsing, bounds; a plan cannot name files or commands |
| Pull request to CI | contributor code | Read-only token, no secrets, no `pull_request_target` |
| Downloads to CI | release archives, actions | Exact versions; checksums; actions pinned by commit |
| Protocol under test to engine | protocol code | Trusted. The engine is not a sandbox. |

## Threats

| ID | Threat | Mitigation | Residual |
|---|---|---|---|
| T1 | A crafted link freezes or crashes the page | Worker isolation, 10 s limit, event cap, confirmation above 200,000 events | The visitor's CPU is busy for up to 10 s |
| T2 | Script injection through parameters | Strict parsing, `textContent` only, Content-Security-Policy | None known |
| T3 | Compromised compiler or CI action | Pins and checksums; provenance attestations | A malicious upstream release that we adopt |
| T4 | A pull request weakens the oracle together with the code | Isolation check, `CODEOWNERS` | A maintainer can override |
| T5 | A pull request publishes a modified site or release | `deploy` runs only on the default branch; releases only from tags | Compromised maintainer account |
| T6 | The compiler wrongly accepts an unsafe program | Compile-fail suite; no unsafe code in our packages; the wasm sandbox | Blood documents known gaps in its ownership checker |
| T7 | False confidence from a passing run | Planted bugs, vacuity checks, differential testing, documented assumptions | Bugs outside the fault model |

## Secrets

The project has none in v0.1. Deployment uses a short-lived identity token issued to the job. `.env` and key files are ignored by Git. Test data uses generated values.

## Randomness

`draw` and `Rng` are predictable by design. They must not be used for keys, nonces or tokens. The documentation of `bloodline.Rng` says so in its first line.

## Supply chain

- `core/`, `examples/` and `wasm/` have no dependencies outside the Blood standard library. `verify` is a test dependency.
- The Lean package has no dependencies.
- The site build has one package dependency (`marked` 15.x), locked by hash in `site/package-lock.json`. `playwright` (with Chromium and Firefox) is used only in CI browser tests and is never bundled into the static site.
- Releases include checksums and provenance.

## Reporting

`SECURITY.md` asks reporters to use private vulnerability reporting on the repository. Only the latest release receives fixes. The aim is a first answer within seven days, without a guarantee, as the project has one maintainer.
