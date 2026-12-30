# 09 Release and versioning

## Milestones

| Milestone | Delivers | Exit criterion |
|---|---|---|
| M0 Foundation | Workspace, CI skeleton, licence, contributor and security documents | A pull request with a deliberate failure is blocked |
| M1 Lean specification | `spec/` with proofs and emitter | PRD M1 |
| M2 Engine | `effects`, `sim`, wasm module, conformance, `run` and `replay` | PRD M2 |
| M3 Detection | Raft, monitors, shrinker | PRD M3 |
| M4 Vein recovery | Vein protocol and harness | PRD M4, subject to OQ-3 |
| M5 Publication | Benchmarks, documentation, visualizer, site, v0.1.0 | PRD M5 |

M2 needs the executable part of M1, not its proofs. The Raft proofs can run in parallel with M2 and M3. M4 depends on M2 only.

## Versioning

Semantic versioning, with the usual reading before 1.0: a minor release may break, a patch release may not. One version number covers all packages, the CLI and the module. Schemas have their own versions ([03-data-model](03-data-model.md#schema-versions)).

A change is breaking if it:

- removes or alters a stable item of [02-public-api](02-public-api.md);
- adds a method to `Protocol` or `Monitor`, or an operation to a service, since implementers must then change;
- changes the log produced by an existing config version;
- changes an exit code or removes a JSON field;
- raises the pinned Blood version to one that refuses source accepted before.

The last point means that most Blood upgrades require a minor release.

## Deprecation

Before 1.0 a stable item is marked deprecated in its documentation and the changelog for at least one minor release before removal, unless a compiler upgrade makes keeping it impossible. The changelog entry gives the replacement.

## Changelog

`CHANGELOG.md` follows the Keep a Changelog layout. A pull request that changes behaviour visible to users adds an entry under `Unreleased`. Entries that change golden hashes or require a newer compiler say so first.

## Contribution workflow

1. Work from an issue. Each issue links to the RFC section it implements.
2. Branch from `main`; one issue per pull request where possible.
3. Run `blood check && blood test && node conformance/gates.mjs`, and for engine changes `node conformance/compare.mjs`.
4. A change in a decision needs an edit to its RFC in a `spec-change` pull request. Replacing a decision needs a new RFC, and the old one is marked superseded.
5. All required checks pass, and a maintainer reviews. Merges are squashed.

RFC status is `Draft`, `Accepted` or `Superseded by RFC-NNNN`. A new RFC uses the template of the existing ones and takes the next number.

## Licence

MIT for code and documentation. It matches Blood itself, and the reference protocols are meant to be copied. Contributions are accepted under the same terms. Every third-party file keeps its notice.

## Release procedure

See [RFC-0016](../rfcs/RFC-0016-toolchain-ci-and-release.md#release).
