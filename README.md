<p align="center">
  <a href="https://abdelstark.github.io/bloodline/">
    <img src="branding/social/card.png" alt="bloodline. One seed. The whole history. Pre-alpha." width="840">
  </a>
</p>

<h1 align="center">bloodline</h1>

<p align="center">
  <strong>Deterministic simulation testing for distributed protocols, in Blood. A failure is a number, and the number brings it back.</strong>
</p>

<p align="center">
  <a href="https://github.com/AbdelStark/bloodline/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/AbdelStark/bloodline/ci.yml?branch=main&label=CI&style=for-the-badge&labelColor=090909" alt="CI status of main"></a>
  <a href="#status"><img src="https://img.shields.io/badge/version-0.1.0-C20F25?style=for-the-badge&labelColor=090909" alt="Version: 0.1.0"></a>
  <a href="https://github.com/anomalyco/blood/releases"><img src="https://img.shields.io/badge/Blood-0.0.28-1F6E96?style=for-the-badge&labelColor=090909" alt="Blood 0.0.28"></a>
  <a href="spec/"><img src="https://img.shields.io/badge/Lean-4.37.1-1F6E96?style=for-the-badge&labelColor=090909" alt="Lean 4.37.1"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/licence-MIT-1F6E96?style=for-the-badge&labelColor=090909" alt="Licence: MIT"></a>
</p>

<p align="center">
  <a href="#quick-start"><strong>Quick start</strong></a> &middot;
  <a href="#how-it-works"><strong>How it works</strong></a> &middot;
  <a href="#status"><strong>Status</strong></a> &middot;
  <a href="SPEC.md"><strong>Spec</strong></a> &middot;
  <a href="https://abdelstark.github.io/bloodline/"><strong>Website</strong></a> &middot;
  <a href="CONTRIBUTING.md"><strong>Contributing</strong></a> &middot;
  <a href="SECURITY.md"><strong>Security</strong></a>
</p>

The worst bugs in distributed systems need an early reply, two crashes and an election, in that order, on a Tuesday. Then they are gone. bloodline runs a whole cluster inside one process and takes the clock, the network, the disk and the randomness from a single seed. It loses messages, splits the network and cuts the power, and seed 7 does it the same way every time.

> [!WARNING]
> bloodline v0.1.0 is a development, testing and teaching tool. Do not run it in production clusters, and do not use its reference protocols (`raft`, `vein`, `echo`) to protect real data or keys. See [docs/spec/06-security.md](docs/spec/06-security.md).

## Quick start

You need [Blood](https://github.com/anomalyco/blood) and a C compiler (Clang 16 or later on Linux), on Linux or an Apple Silicon Mac.

```sh
git clone https://github.com/AbdelStark/bloodline && cd bloodline
blood toolchain install 0.0.28
blood run --release bloodline_cli.main -- replay --protocol echo --seed 7 --profile storm
```

```text
seed 7: ok (76489 records, trace_hash=06ed51bb74c4f51b)
```

Run it again: same records, same hash. `--print` shows what happened, and a range keeps it short:

```sh
blood run --release bloodline_cli.main -- replay --protocol echo --seed 7 --profile storm --print 3:12
```

```text
     3  0.000000s  --  Epoch      epoch=0 blocked=0
     4  0.000000s  n0  Boot       inc=0
     5  0.000000s  n1  Boot       inc=0
     6  0.000000s  n2  Boot       inc=0
     7  0.010545s  n0  Timer      id=0
     8  0.010545s  n0  Write      file=2 off=1539 len=700
     9  0.013466s  n1  Timer      id=0
    10  0.013466s  n1  Write      file=2 off=3249 len=700
    11  0.013466s  n1  Fsync      file=2 size=3949
    12  0.018806s  n2  Timer      id=0
    13  0.018806s  n2  Write      file=2 off=2916 len=700
    14  0.018806s  n2  Fsync      file=2 size=3616
```

Now a thousand storms:

```sh
blood run --release bloodline_cli.main -- run --protocol echo --seeds 0:1000 --profile storm
```

They come to 20,000,000 events, with about 1.2 million dropped messages, 2.1 million reordered ones and 59,305 crashes. A run that violates a monitor prints the seed that replays it.

### Use it as a library

To test a protocol of your own, add the library to your package:

```sh
blood pkg add github:AbdelStark/bloodline@v0.1.0 --path core --name bloodline
```

`--name bloodline` is required. The package is in the directory `core`, so Blood cannot take the name from the path.

## Status

v0.1.0 is feature complete across all five milestones (`M0` to `M5`).

| Part | Lean model | Blood |
|---|---|---|
| Event loop, network, disk, faults | Yes | Yes |
| Monitors | Yes | Yes |
| `echo` protocol | Yes | Yes |
| `raft` protocol (leases and local reads) | Yes | Yes |
| `vein` protocol (`ReferenceVein`) | Yes | Yes |
| Planted bugs that the monitors must find | Yes | Yes |
| `run`, `replay` and `shrink` commands | | Yes |
| Interactive `/play/` visualizer (wasm32) | | Yes |
| Benchmarks and live `/benchmarks/` charts | | Yes |

The [website](https://abdelstark.github.io/bloodline/) hosts the interactive `/play/` visualizer, live `/benchmarks/` figures from `bench/baseline.json`, and the [user guides](docs/guide/getting-started.md). `sanguine` integration behind the Vein interface (`#65`) is carried over until `sanguine` tags its first Blood 0.0.28 `VeinState` release. The [implementation tracker](docs/roadmap/IMPLEMENTATION.md) lists all milestones and issues.

## How it works

```mermaid
flowchart LR
    S[seed and fault profile] --> E[simulator]
    E <--> N[your protocol on every node]
    E --> L[event log]
    L --> M[monitors]
    M -- "violation" --> R[replay the seed]
    A[Lean model, same seed] -- "event log" --> C{same bytes?}
    L --> C
```

- **The protocol cannot cheat.** Core packages declare `caps: []`, so the compiler refuses the real clock, the real network and the real disk. A protocol asks for time and storage as services, and the simulator provides them.
- **A crash loses what was not synced.** The disk keeps written and durable bytes apart, because that is where many protocols go wrong.
- **There are two simulators.** The Lean model and the Blood engines (native and wasm32) produce the same binary log for the same seed. All 256 runs in `conformance/golden.tsv` across `echo`, `raft` and `vein`, plus 1,500 randomized differential runs in CI, match byte for byte.
- **A silent test is suspicious.** The model has planted bugs, and the monitors have to find them.

### What is proved

About the **Lean model**, not the Blood code (23 audited theorems in `spec/Bloodline/Audit.lean`, standard axioms only):

- A crash keeps every synced byte. Any other byte is what was durable before, or part of a write that was pending (`DISK-1..3`).
- Vein, a counter service, never issues a number twice, provided that its anchor holds (`VEIN-1..2`).
- Raft without planted bugs has at most one leader per term, matching logs, and leader completeness for committed entries, for up to 8 nodes (`RAFT-1..3`). With `VoteAmnesia`, a two-leader counterexample is proved.

## Repository layout

| Directory | Contents |
|---|---|
| `core/` | Effect boundary, simulator and monitors (`caps: []`) |
| `examples/` | Reference protocols (`caps: []`) |
| `spec/` | Lean 4 model and proofs |
| `conformance/` | Comparison of the engines, golden table and programs that must not compile |
| `cli/` | The `bloodline` command |
| `wasm/` | WebAssembly entry points |
| `live/` | Loopback transport and disk adapters with live Raft smoke test |
| `bench/` | Benchmarks, baseline (`bench/baseline.json`) and regression comparator |
| `docs/` | Specification, RFCs, user guides (`docs/guide/`) and roadmap |
| `site/` | Static site, interactive `/play/` visualizer and `/benchmarks/` charts |

## Development

With Node.js 24 as well:

```sh
blood check && blood lint && blood test
node scripts/check-links.mjs
node conformance/gates.mjs
```

[CONTRIBUTING.md](CONTRIBUTING.md) has the review rules and the other gates, and [AGENTS.md](AGENTS.md) is the short version for coding agents. The design is in [SPEC.md](SPEC.md) and its RFCs, and [CHANGELOG.md](CHANGELOG.md) says what changed. Report vulnerabilities as [SECURITY.md](SECURITY.md) describes.

## Citation

To cite bloodline, use the "Cite this repository" button on GitHub, or [CITATION.cff](CITATION.cff) for v0.1.0.

## Licence

[MIT](LICENSE).

## The other four

bloodline is one of five experiments in the same language, each with a Lean model beside the code: [sanguine](https://github.com/AbdelStark/sanguine) (post-quantum cryptography), [bloodtorch](https://github.com/AbdelStark/bloodtorch) (neural-network inference), [hemoterm](https://github.com/AbdelStark/hemoterm) (a terminal coding agent), [hematome](https://github.com/AbdelStark/hematome) (a WebAssembly sandbox). Their [shared site](https://abdelstark.github.io/blood-arc/) shows them side by side.
