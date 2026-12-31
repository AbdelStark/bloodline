# RFC-0016: Toolchain pinning, CI gates and release

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M0

## Summary

The project pins exact compiler versions and upgrades them only in dedicated pull requests. One CI workflow runs all gates, and the Pages deployment and release jobs depend on all of them.

## Motivation

Blood is pre-alpha, with no compatibility promise before 1.0, and published five releases between 2026-12-26 and 2026-12-30. An unpinned toolchain would break the build and could change logs. FR9 requires the site to be published only after proof, determinism, shrinker and wasm gates pass.

## Goals

- A fresh clone builds the same way on a contributor's machine and in CI.
- No path to publication bypasses a gate.

## Non-Goals

- Supporting several compiler versions.
- Windows. It is experimental in Blood itself.

## Proposed Design

### Pins

| Tool | Version | Where | Reason |
|---|---|---|---|
| Blood | 0.0.28 exactly | `toolchain` in `workspace.blood` | No compatibility between releases |
| Lean | 4.37.1 exactly | `spec/lean-toolchain` | Proofs and generated code are version-sensitive |
| Node.js | 24.x | `.node-version` | Scripts and wasm runner; stable APIs only |
| Clang and LLD | Ubuntu 24.04 packages, with wasm32 backend | CI image | Needed to link wasm. Any version accepted by the pinned Blood release works. |
| CI actions | full commit SHA | workflow files | Tags can be moved |
| Site Markdown renderer | exact version and lockfile | `site/package-lock.json` | The only package dependency |

`core/` and `examples/` have no package dependencies. `core/` has one test dependency, Blood's `verify`, locked to the compiler version.

**Upgrade procedure.** One pull request changes one pin, runs every gate including the nightly set, and records any golden hash change. A Blood upgrade that changes a golden hash is treated as a possible miscompilation until explained, because the engine relies on no unspecified behaviour. The pin is reviewed at the start of each milestone.

### Workspace

```blood
// workspace.blood
Workspace {
    members: ["core", "examples", "wasm", "live", "cli", "bench"]
    toolchain: "0.0.28"
}
```

### CI jobs

| Job | Runs on | Content | Required for merge |
|---|---|---|---|
| `spec` | Linux | `lake build`, axiom audit, forbidden tokens | yes |
| `build-test` | Linux x86-64, macOS arm64 | `blood check`, `blood lint`, `blood test` | yes |
| `gates` | Linux | source gates, compile-fail suite, isolation | yes |
| `wasm` | Linux | module build, empty import list, size gate | yes |
| `conformance` | Linux, macOS | RFC-0012, pull-request row | yes |
| `safety` | Linux | 10,000 seeds per Raft configuration, 5,000 Vein seeds, planted bugs found and shrunk | yes |
| `site` | Linux | site build, JavaScript tests, browser tests | yes, once the site exists |
| `docs` | Linux | link check over `docs/` and `SPEC.md` | yes |
| `nightly` | Linux, macOS | 100,000 Raft seeds per configuration, 50,000 Vein seeds, 20,000 random conformance runs | for release |
| `bench` | Linux | RFC-0015 | no |
| `deploy` | Linux | publishes `site-dist/` | runs on the default branch after all required jobs |

Default permissions are `contents: read`. Only `deploy` has `pages: write` and `id-token: write`. Pull requests from forks get no secrets, and `pull_request_target` is not used.

A nightly failure opens an issue with the failing command.

### Release

1. A release pull request updates the version in `core/package.blood` and `CHANGELOG.md`.
2. The nightly set passes on the merge commit.
3. A maintainer pushes the tag `vX.Y.Z`.
4. The release job rebuilds from the tag, checks that the tag matches the manifest, and publishes the CLI for Linux x86-64 and macOS arm64, `bloodline.wasm`, `SHA256SUMS`, and build provenance attestations.

Milestones M1 to M5 are tagged as pre-releases, `v0.1.0-m1` to `v0.1.0-m5`. `v0.1.0` follows M5.

Users depend on the library by Git tag, as Blood has no central registry: `blood pkg add github:AbdelStark/bloodline@v0.1.0 --path core --name bloodline`. The name is required, because Blood cannot take it from the directory `core`.

### Failure modes

| Failure | Response |
|---|---|
| Pinned compiler release is withdrawn | CI keeps a cached copy; the project moves to the nearest available version by the upgrade procedure |
| Flaky job | Treated as a bug. Automatic retry is allowed only for downloads. |
| Deployment fails | The previous site stays up |

## Alternatives Considered

- **Track the latest Blood release.** Gets fixes sooner, at the price of unplanned breakage.
- **Vendor the compiler.** Robust against withdrawal, but adds large binaries.
- **Run the 100,000-seed gate on each pull request.** At the target throughput it takes about 35 minutes of one core per configuration. Nightly is enough.

## Drawbacks

- Upgrades are manual work, and the pin will usually be behind.
- macOS runners are slower to start, which lengthens pull-request checks.

## Migration / Rollout

M0. Jobs are added as the parts they test arrive. A job that exists is required from its first day.

## Testing Strategy

- A pull request with a deliberate failure in each job, to confirm that the merge is blocked and the site is not deployed.
- A dry run of the release job on a pre-release tag before `v0.1.0-m1`.
- Workflow files are linted in `gates`.

## Open Questions

None.

## References

- FR9, M5; PRD section 6.
- Blood 0.0.28 guide cards `packages` and `upgrading`.
