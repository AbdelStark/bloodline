# 02 Public API

This section lists what users may depend on. Signatures are in the RFCs; this is the index and the stability contract.

## Library: package `bloodline`

| Item | Kind | Stability | Defined in |
|---|---|---|---|
| `Net`, `Disk`, `Clock`, `Rng`, `Probe` | services | stable in 0.1.x | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md#services) |
| `Protocol` | service | stable in 0.1.x | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md#protocol-interface) |
| `NodeId`, `FileId`, `TimerId`, `Crash` | types | stable in 0.1.x | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md#base-types) |
| `WalBatch`, `StagedBatch`, `Lease`, `Frame`, `Wal`, `Recovered` | types | stable in 0.1.x | [RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md#tokens) |
| `Config`, `ConfigError`, profiles | types | stable in 0.1.x | [RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md#config-version-1-80-bytes) |
| `Sim`, `run`, `FaultFilter`, `RunResult` | layer bundle, function, types | stable in 0.1.x | [RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md#entry-point) |
| `Monitor`, `Builtin`, `Observation`, `Violation` | service, layer, types | stable in 0.1.x | [RFC-0007](../rfcs/RFC-0007-online-monitors.md#interface) |
| `shrink`, `ShrinkOptions`, `ShrinkResult` | function, types | stable in 0.1.x | [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md#interface) |
| `draw`, `below`, `chance` | functions | normative | [RFC-0002](../rfcs/RFC-0002-keyed-randomness.md#draw-function) |
| `examples/` packages | | none; read, copy, do not depend | [RFC-0009](../rfcs/RFC-0009-raft-reference.md), [RFC-0010](../rfcs/RFC-0010-vein-recovery.md) |
| `live/` package | | none | [RFC-0001](../rfcs/RFC-0001-effect-boundary.md) |

Everything else is `priv`. Blood treats an item with neither `pub` nor `priv` as public, so `core/` marks every item explicitly, and source gate G-VIS checks it.

### Minimal use

```blood
namespace my_app

pub fn first_failure(cfg: bloodline.Config) -> Option<bloodline.RunResult> {
    for seed in 0u64..1000 {
        let r = provide {
            bloodline.Sim, MyProtocol(), bloodline.Builtin(bloodline.MonitorSet.raft())
        } {
            bloodline.run(cfg, seed, bloodline.FaultFilter.All, false)
        }
        if r.violation.is_some() { return Option.Some(move r) }
    }
    Option.None
}
```

`Sim` is a layer bundle: the engine state and the five simulated services. `run` resets it, so one `provide` block may contain several runs. The calling package needs no capabilities.

## Command line

Commands, options, JSON schemas and exit codes: [RFC-0013](../rfcs/RFC-0013-command-line.md). Exit codes and JSON fields are stable in 0.1.x. Text output is not.

## WebAssembly module

`bl_abi_version`, `bl_profile`, `bl_run`: [RFC-0014](../rfcs/RFC-0014-wasm-module-and-visualizer.md#module-interface). `bl_abi_version` changes when a signature or status code does.

## File and URL formats

| Format | Version field | Defined in |
|---|---|---|
| Config bytes, share links | byte 0 | [RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md#config-version-1-80-bytes) |
| Event log | header `u16` | [RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md#log-header-96-bytes) |
| Plan file | `bloodline.plan/1` | [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md#plan-file) |
| Run report | `bloodline.run/1` | [RFC-0013](../rfcs/RFC-0013-command-line.md#json-output) |
| Benchmark result | `bloodline.bench/1` | [RFC-0015](../rfcs/RFC-0015-benchmarks.md#result-document) |

## Compatibility promise

Within 0.1.x: source written against the stable items compiles, given the pinned Blood version; a share link reproduces the same log; JSON objects may gain fields but not lose or redefine them. Between 0.x minor versions anything may change, with an entry in the changelog. Policy: [09-release-and-versioning](09-release-and-versioning.md#versioning).
