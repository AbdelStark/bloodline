<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="branding/logo/lockup-dark.svg">
    <img src="branding/logo/lockup-light.svg" alt="bloodline" height="64">
  </picture>
</h1>

Deterministic simulation testing framework for distributed protocols, built in Blood with a Lean 4 formal specification and a WebAssembly visualizer target.

## Status

Pre-alpha (`v0.1` in active development). There is no stability guarantee before `v1.0`, and the pinned Blood compiler (`0.0.28`) is pre-alpha.

> **Warning:** `v0.1` is a development and testing tool. It must not be used in production clusters, and its reference protocols (`raft`, `vein`, `echo`) must not be used to protect real data or keys. See [docs/spec/06-security.md](docs/spec/06-security.md).

## Specification

The [website](https://abdelstark.github.io/bloodline/) shows recorded runs of the Lean model and has the guides.

The authoritative design lives in [SPEC.md](SPEC.md), the spec documents under [docs/spec/](docs/spec/00-overview.md), and the accepted RFCs under [docs/rfcs/](docs/rfcs/RFC-0001-effect-boundary.md).

## Workspace layout

| Directory | Package | Role |
|---|---|---|
| `core/` | `bloodline` | Effect boundary, simulator, monitors, trace shrinker (`caps: []`) |
| `examples/` | `bloodline_examples` | Reference protocols (`raft`, `vein`, `echo`) (`caps: []`) |
| `wasm/` | `bloodline_wasm` | WebAssembly exported entry points (`caps: []`, `ffi: bl_*`) |
| `live/` | `bloodline_live` | Host loopback smoke-test adapters |
| `cli/` | `bloodline_cli` | Command-line runner |
| `bench/` | `bloodline_bench` | Benchmark runner |

## Building and testing

Requires Blood `0.0.28` (pinned in `workspace.blood`) and Node.js `24` (pinned in `.node-version`).

```sh
blood check
blood lint
blood test
```

Check documentation links and anchors offline:

```sh
node --test scripts/check-links.test.mjs
node scripts/check-links.mjs
```

## Contributing and security

- Contribution rules and review checklist: [CONTRIBUTING.md](CONTRIBUTING.md)
- Vulnerability reporting: [SECURITY.md](SECURITY.md)
- Changelog: [CHANGELOG.md](CHANGELOG.md)
- Licence: [MIT](LICENSE)
