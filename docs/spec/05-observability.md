# 05 Observability

## Event log

The event log is the primary diagnostic. It is complete: every protocol call, visible operation, fault and observation is a record, and the final disk images are included. Format: [RFC-0006](../rfcs/RFC-0006-event-log-and-config-codec.md#record-32-bytes).

- **OBS-LOG-1.** The log contains nothing that differs between runs of the same input: no wall-clock time, host name, path or version string.
- **OBS-LOG-2.** Every injected fault has a `Fault` record carrying its identifier, written when it takes effect.
- **OBS-LOG-3.** Turning the log off does not change the run. The trace hash is computed either way.

## What each consumer shows

| Consumer | View |
|---|---|
| `bloodline run` | One line per failure, with commands to replay, shrink and view it |
| `bloodline replay --print` | Decoded records, one per line: index, time, node, kind, fields |
| Visualizer | Topology, timeline and record table, all from the log |
| Conformance | First differing record with context |

A decoded line looks like this:

```
   913  1.204113s  n2  Observe    LeaderElected term=4
```

## Run counters

`RunResult` carries steps, records, virtual time and the fired faults. `run --json` adds totals and elapsed time. Vacuity tests use these counters and the log to show that a seed set actually reached elections after crashes, truncations, withheld votes and so on ([RFC-0009](../rfcs/RFC-0009-raft-reference.md#testing-strategy)). A passing run that exercised nothing is a failing test.

## Diagnostics from tools

- Standard output carries results only, standard error progress and errors.
- With `--json`, standard output is exactly one JSON document.
- Progress is shown only on a terminal, at most ten updates per second.
- `NO_COLOR` is honoured.

There is no tracing or metrics export. The tools are short-lived local processes, and the log already holds more than a trace would.

## CI observability

Each job writes a summary: seeds run, faults by class, violations, conformance counts, module size, benchmark table with changes from baseline. Failing jobs upload the failing input and both logs as artifacts, kept for 14 days.

## Redaction

- **RED-1.** Message and disk contents never enter the log. Records hold lengths and 64-bit digests.
- **RED-2.** Digests are not a confidentiality measure. Short or guessable payloads can be recovered from them. Do not run a simulation on real secrets.
- **RED-3.** The Vein harness handles indices only, never key material.
- **RED-4.** Benchmark documents record the CPU model, core count and operating system, and no host or user name.
- **RED-5.** The site collects nothing and makes no third-party requests. Seeds and settings stay in the URL, which the reader's browser history and any site the link is posted to will see.
