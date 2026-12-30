# RFC-0013: Command-line interface

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M3

## Summary

The `bloodline` binary has three commands, `run`, `replay` and `shrink`. It is the only place where seeds run in parallel. Output is text by default and one JSON object with `--json`. Exit codes separate "found a violation" from "the tool failed".

## Motivation

PRD section 4 names the three commands. The scope section assigns parallel seed exploration to the native CLI. CI needs exit codes and machine-readable output.

## Goals

- Any violation printed can be pasted back as a command that reproduces it.
- Results do not depend on the number of workers.

## Non-Goals

- Running protocols other than the bundled ones. Users of the library write their own `main` around `run`.
- Configuration files.

## Proposed Design

```
bloodline run    [CONFIG] [--seeds START:COUNT] [--workers N] [--keep-going] [--json]
bloodline replay ([CONFIG] --seed U64 | --plan FILE) [--log FILE] [--print [FROM:COUNT]] [--json]
bloodline shrink [CONFIG] --seed U64 [--max-runs N] [--out FILE] [--json]
bloodline --version

CONFIG:
  --protocol raft|vein|echo default raft
  --nodes N                 default 3 for raft and echo, 1 for vein
  --bug NAME                vote-amnesia | ack-before-fsync | issue-before-sync
  --profile NAME            calm | default | storm
  --set FIELD=VALUE         override one config field by its RFC-0006 name; repeatable
  --chaos BASE64URL         full config from a share link; excludes the options above
```

Defaults: `--seeds 0:1000`, `--workers` equal to the pool width, `--max-runs 2000`.

**run** executes each seed once without keeping logs. It stops at the lowest failing seed: when a worker finds a violation at seed `s`, seeds above `s` are cancelled and seeds below `s` finish. The reported seed is therefore the same for any worker count. `--keep-going` runs everything and lists all failures in ascending order.

**replay** executes one seed twice and compares trace hashes, which makes every replay a determinism check. `--log` writes the binary log, `--print` a table of decoded records. With `--plan`, config, seed and faults come from the file, and the recorded hash must match.

**shrink** runs RFC-0008 and writes the plan to `--out`, or to standard output.

### Text output

```
seed 4711: TwoLeaders at event 913 (t=1.204s, node 2, term 4)
  replay: bloodline replay --chaos AQEB... --seed 4711
  shrink: bloodline shrink --chaos AQEB... --seed 4711
  view:   https://abdelstark.github.io/bloodline/play/?seed=4711&chaos=AQEB...
```

Progress goes to standard error, only when it is a terminal.

### JSON output

```json
{
  "schema": "bloodline.run/1",
  "engine_version": "0.1.0",
  "config": "<base64url>",
  "seeds": { "start": "0", "count": "1000", "completed": "1000" },
  "failures": [
    { "seed": "4711", "kind": 1, "name": "TwoLeaders", "event_index": 913,
      "time_us": "1204113", "trace_hash": "06d5573923c6cdfc" }
  ],
  "events": "19944310",
  "elapsed_ms": 1840
}
```

`run --json` and `replay --json` both emit `bloodline.run/1` (for `replay`, `seeds` is `{ "start": "<seed>", "count": "1", "completed": "1" }`). `shrink --json` emits the `bloodline.plan/1` object of [RFC-0008](RFC-0008-trace-shrinker.md#plan-file) to standard output (and also writes it to `--out` if given).

### Exit codes

| Code | Meaning |
|---|---|
| 0 | Completed, no violation |
| 2 | Invalid arguments, config or plan file |
| 3 | File error |
| 10 | Violation found (`run`, `replay`), or shrunk successfully (`shrink`) |
| 11 | Nondeterminism: two runs of one input differ, or a plan's hash does not match |
| 12 | `shrink` was given a seed that does not fail |

Codes 1 and 101 are not used, because Blood programs exit with 1 on an uncaught failure and 101 on a trap. Seeing either means a bug in this tool. A trap ends the whole process without naming the seed, so with `--workers 1` `run` prints each seed to standard error before starting it.

### Implementation

Argument parsing uses `std.cli`. Parallelism uses `std.tasks.par_map_dynamic` with `std.tasks.PoolTasks`, in batches of 64 seeds. A prototype confirmed that layers can be provided inside pool workers and that the results equal the sequential ones.

### Failure modes

| Failure | Response |
|---|---|
| `--set` with an unknown field or a value out of range | Exit 2, naming the field and its bounds |
| Output file cannot be written | Exit 3; nothing is reported as success |
| Interrupted | The process ends; no partial JSON is written, since JSON is printed once at the end |

## Alternatives Considered

- **Exit 1 for violations**, as test runners do. Cannot be told apart from an uncaught failure in the tool.
- **Report the first violation found by wall-clock time.** Faster to stop, but the answer then depends on scheduling.
- **Subcommands per protocol.** Duplicates every option.

## Drawbacks

- Finishing lower seeds after a hit costs up to one batch per worker.
- `replay` does the work twice.

## Migration / Rollout

`run` and `replay` in M2, for determinism tests; `shrink` in M3. JSON schemas follow the versioning rules of [09-release-and-versioning](../spec/09-release-and-versioning.md).

## Testing Strategy

- `run` with 1, 2 and 8 workers over seeds containing three failures gives identical JSON apart from `elapsed_ms`.
- Each exit code has a test.
- The `replay` line printed by `run` reproduces the same event index and hash.
- `--chaos` conflicts with `--profile`; `--set drop_ppm=1000001` is refused.
- JSON output parses and matches the schema fixture.

## Open Questions

None.

## References

- PRD sections 2 and 4 (`cli`).
