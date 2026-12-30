# Getting started

This guide installs the pinned toolchain, runs deterministic simulations, finds and shrinks a planted Raft failure, and runs the loopback smoke test.

bloodline is pre-alpha. It is a testing tool and must not run in production clusters.

## Prerequisites

Install the pinned Blood toolchain (`0.0.28`), a C compiler (Clang 16 or later on Linux, or Apple Clang on macOS), and Node.js 24.

```sh
blood toolchain install 0.0.28
blood --version
```

Verify that the repository checks, lints, and passes its unit tests:

```sh
blood check
blood lint
blood test
```

## Run a seeded simulation

The CLI binary lives in `bloodline_cli.main`. Build it once in release mode for fast runs:

```sh
blood build --release bloodline_cli.main -o /tmp/bloodline
```

Run ten seeds of 3-node Raft under the `default` fault profile:

```sh
/tmp/bloodline run --protocol raft --profile default --seeds 1:10
```

Every run exits `0` when no safety invariant is violated. The same seed and configuration always produce the same event log and the same 64-bit FNV-1a trace hash.

## Catch a planted Raft bug

bloodline ships two planted Raft bugs so you can verify that the safety monitors catch real failures. Replay seed `5` under the `storm` profile with `ack-before-fsync` enabled:

```sh
/tmp/bloodline replay --protocol raft --profile storm --bug ack-before-fsync --seed 5
```

This command exits `10` (safety violation found) and prints the violating event index and trace hash `e5c68968031df7b4` for `CommittedEntryLost` under the 5,000-event golden budget (`--set max_events=5000`).

To inspect the exact record sequence around the failure, pass `--print`:

```sh
/tmp/bloodline replay --protocol raft --profile storm --bug ack-before-fsync --seed 5 --set max_events=5000 --print 3600:40
```

## Shrink a failing seed to its minimal cause

A failing run may contain dozens of faults that did not matter. The shrinker removes faults in four phases until removing any remaining fault loses the violation, then writes a self-contained JSON plan file:

```sh
/tmp/bloodline shrink --protocol raft --profile default --bug vote-amnesia --seed 37393 --out /tmp/vote-amnesia.plan.json
```

Replay the saved plan to verify that the shrunk trace reproduces the exact violation and trace hash:

```sh
/tmp/bloodline replay --plan /tmp/vote-amnesia.plan.json
```

Exit code `10` confirms the violation reproduced and the trace hash matched. Exit code `11` means nondeterminism or a hash mismatch.

## Run on real loopback sockets and files

Protocols written against bloodline's five services run on live host adapters without code changes. Run the 100-request Raft restart smoke test over loopback sockets and real disk files:

```sh
blood test live
```

## Open a seed in the browser

Any failing run can be shared as a URL with `seed` and `chaos` parameters on `/play/`. The browser loads the freestanding `bloodline.wasm` module inside a Web Worker and produces the same trace hash byte for byte as the native CLI.

## Next steps

- Write your own protocol against the five deterministic services in [Writing a protocol](writing-a-protocol.md).
- Read the CLI flags and exit codes in [RFC-0013](../rfcs/RFC-0013-command-line.md).
- Read the fault model and bounds in [RFC-0003](../rfcs/RFC-0003-scheduler-and-fault-engine.md).
