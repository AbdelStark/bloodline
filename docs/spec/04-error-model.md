# 04 Error model

## Principle

A simulated failure is data, a finding is a result, and a bug in the tool is a trap. The three never share a channel.

## Taxonomy

| Class | Representation | Raised by | Handled by |
|---|---|---|---|
| Simulated crash | `fails { Crash }` | simulated `Net`, `Disk` | Protocol code disposes of tokens and re-raises; the engine restarts the node |
| Safety violation | `RunResult.violation` | monitors | Caller: report, shrink, exit 10 |
| Invalid input | `fails { ConfigError }`, plan errors | codecs, validation | CLI exits 2; page shows a message |
| Shrink refusal | `fails { ShrinkError }` | `shrink` | CLI exits 12 for `NoViolation`, 11 for `Unstable` |
| Nondeterminism | hash mismatch | `replay`, conformance | Exit 11; CI fails |
| Host I/O | `fails { std.sys.IoError }` | `cli`, `live`, `bench` only | Exit 3 with path and cause |
| Broken contract | trap (`requires_violation`, `integer_overflow`, `bounds_check`, `assertion_failed`) | anywhere | Process exits 101; wasm instance is discarded |

## Rules

- **ERR-1.** `core/` has no I/O errors, because it performs no I/O.
- **ERR-2.** Every error enum is closed, and callers match it in full. `_ => ..` arms on error types are allowed only to re-raise.
- **ERR-3.** Messages name the field, value and allowed range, or the file and cause.
- **ERR-4.** A trap means a bug in bloodline or in the protocol under test, never bad user input. Input reaches typed validation first.
- **ERR-5.** Nothing is retried automatically except downloads in CI.
- **ERR-6.** No component converts a violation into a pass. An aborted, partial or budget-limited result says so in its output.

## Failure modes across components

| Failure | Detected by | Response |
|---|---|---|
| Native and wasm logs differ | conformance, comparing bytes | Report first differing record; block merge |
| Lean and Blood logs differ | conformance | Same. The RFC text decides which side is wrong. |
| Protocol swallows `Crash` | dead flag | Later operations fail; node crashes after the handler |
| Protocol loops forever | CI job timeout; 10 s limit in the page | Job fails; worker is replaced |
| Protocol omits observations | contiguity and leadership rules; planted-bug tests | `MalformedObservation`, or a failing test |
| Shrinker budget runs out | run counter | Partial plan with `minimal: false` |
| Log file truncated | size and `End` check | Reader error |
| Share link damaged or from a newer version | strict decoder | Message; nothing runs |
| Run exceeds page memory | allocation returns 0, or trap | `memory` error with advice |
| Compiler accepts a dropped token after an upgrade | compile-fail suite | Upgrade pull request fails |
| Seed fails only on one platform | conformance on both CI platforms | Treated as a determinism bug |

## Recovery

Runs hold no external state, so the recovery for any engine failure is to run again with the same input. The CLI prints that command. Output files are written to a temporary name in the target directory and renamed, so an interrupted write leaves no partial plan or log.
