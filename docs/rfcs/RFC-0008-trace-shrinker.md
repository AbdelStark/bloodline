# RFC-0008: Trace shrinker

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M3

## Summary

The shrinker takes a failing `(config, seed)` and finds a small set of faults that still produces the same kind of violation. It re-runs the simulator with a fault filter, removing faults by epoch and class first and then by delta debugging on single faults. The result is a plan file that replays deterministically.

## Motivation

PRD section 2 asks for a delta-debugging minimizer over fault events. PRD section 6 names the risk that shrinking stalls on long histories and prescribes grouping before single-event removal, plus a step budget.

## Goals

- If the budget is not exhausted, the result is 1-minimal: removing any one remaining fault loses the violation.
- Same input and budget give the same output, on every platform.
- The planted Raft bugs shrink within the settled thresholds in [Open Questions](#open-questions): at most 20 faults for `AckBeforeFsync` and at most 64 faults for `VoteAmnesia`, with `minimal = true` within 2,000 runs.

## Non-Goals

- A globally minimal fault set.
- Shrinking latencies, request arguments or the node count.
- Shrinking in the browser.

## Proposed Design

### Interface

```blood
pub struct ShrinkOptions { max_runs: u32 = 2_000 }

pub struct ShrinkResult {
    faults: Vec<u64>,           // sorted identifiers that must fire
    violation: Violation,
    event_index: u64,
    runs: u32,
    minimal: bool,              // false when the budget ran out
    initial_faults: u64,
}

pub fn shrink(cfg: Config, seed: u64, opts: ShrinkOptions, run: (Config, FaultFilter) -> RunResult)
    -> ShrinkResult fails { ShrinkError }

pub enum ShrinkError {
    NoViolation,                // the original run passes
    Unstable,                   // re-running a kept set did not reproduce its violation
}
```

`run` is a closure so that the shrinker works for any protocol layer. It receives the config because the shrinker lowers `max_events` for candidate runs. The CLI passes one that calls `run_protocol`.

### Test function

`test(S)` runs with `FaultFilter.Only(S)` and succeeds if the run violates with the same `ViolationKind` as the original. Matching the kind and not the exact node or term lets the trace simplify, while preventing the shrinker from drifting to an unrelated bug.

Under `Only(S)`, a fault that becomes reachable because the trajectory changed is suppressed unless it is in `S`. The set of fired faults is therefore always a subset of `S`.

After every success the candidate becomes `fired(S)`, the faults that actually fired. This often removes many at once.

### Algorithm

```
C = fired(run(All)); require a violation, else NoViolation
C = fired(Only(C))              -- must reproduce, else Unstable

phase 1, classes:   for each fault class, in the order
                    ClockJump, Drift, Duplicate, Reorder, SectorTear, SectorLose,
                    Drop, Partition, Crash, Rollback:
                        if test(C without the class): C = fired
phase 2, epochs:    ddmin over the groups of C sharing an epoch
phase 3, faults:    ddmin over single identifiers
phase 4, sweep:     repeat { for each f in C: if test(C - f): C = fired }
                    until a full pass removes nothing
```

`ddmin` is Zeller and Hildebrandt's algorithm: split into `n` parts, try each part, then each complement, then double `n`. Groups and identifiers are visited in ascending order.

The epoch of a fault is `FiredFault.epoch` from the run that produced `C`. `Drift` has epoch 0.

Phase 4 gives 1-minimality. Runs are cached by the sorted identifier list, so repeated candidates cost nothing and do not count against the budget.

The budget counts simulator runs. When it runs out, the best candidate so far is returned with `minimal = false`.

A candidate run stops at its violation. A passing candidate costs the full `max_events`, so before phase 1 the shrinker lowers `max_events` to twice the step count of the original violation. The lowered value applies to candidate runs only; the plan records the original config.

### Plan file

JSON, UTF-8, one object:

```json
{
  "schema": "bloodline.plan/1",
  "seed": "42",
  "config": "<base64url, as in share links>",
  "faults": ["360569445166350345"],
  "violation": { "kind": 1, "name": "TwoLeaders", "event_index": 913 },
  "minimal": true,
  "runs": 214,
  "trace_hash": "06d5573923c6cdfc"
}
```

64-bit integers are decimal strings, because JSON consumers commonly lose precision above 2^53. `bloodline replay --plan FILE` re-runs it and fails if the trace hash differs.

### Failure modes

| Failure | Response |
|---|---|
| Original run passes | `NoViolation` |
| A kept set fails to reproduce | `Unstable`. The engine is not deterministic; the CLI exits with the determinism code. |
| Budget exhausted | Partial result, `minimal = false` |
| Plan names an identifier that never fires | Accepted on replay, listed as unused |

## Alternatives Considered

- **Shrink a choice tape**, as property-based testing libraries do. Rejected with the sequential stream in RFC-0002.
- **Bisect the seed space** for a seed with a shorter failure. Cheap and sometimes effective, but unrelated to the failure being debugged.
- **Remove events from a recorded log.** The result may not be an execution of the protocol at all.
- **Match the exact violation, including term and node.** Blocks useful reductions, since removing an early election changes every later term.

## Drawbacks

- Each candidate is a full simulation.
- The violation can move to a different node or term during shrinking.
- Different bugs with the same violation kind are not told apart.

## Migration / Rollout

M3, after the monitors. The plan schema is versioned separately from the config.

## Testing Strategy

- Synthetic `run` closures with a known answer: violation iff `{a, b}` is in the set; iff any of ten faults is; iff the set has at least three members. Check the result and 1-minimality.
- Budget of 1, and a budget that ends inside phase 3: a valid partial result.
- Planted Raft bugs: from each golden failing seed, a result within the settled thresholds (at most 20 faults for `AckBeforeFsync`, at most 64 faults for `VoteAmnesia`) and `minimal = true` within 2,000 runs.
- For every golden result, remove each fault in turn and confirm that the violation disappears.
- Same plan bytes on two platforms.
- `Unstable` with a closure that alternates its answer.

## Open Questions

- **OQ-2: thresholds for the planted bugs (Resolved).** Measured over the first 100 failing seeds per Raft bug mode on the `default` profile (3 nodes, `max_events = 20,000`, `max_runs = 2,000`, release build of `bloodline_cli.main`, 12 parallel workers on macOS arm64, Blood 0.0.28):

  | Bug mode | Failing seeds (scanned) | `minimal = true` | Remaining faults (p50 / p95 / max) | Runs (p50 / p95 / max) | Wall time per seed (p50 / p95, 12 workers) |
  |---|---|---|---|---|---|
  | `AckBeforeFsync` | 100 (2,000) | 99/100 (99.0%) | 6 / 28 / 74 (minimal only: 6 / 28 / 40) | 126 / 1,133 / 2,000 | 3.1 s / 32.4 s (90.4 s total) |
  | `VoteAmnesia` | 100 (160,000) | 52/100 (52.0%) | 59 / 222 / 289 (minimal only: 32 / 62 / 66) | 1,795 / 2,000 / 2,000 | 51.6 s / 70.3 s (365.9 s total) |

  Golden failing seeds (`max_runs = 2,000`, all `minimal = true` with 1-minimality verified):
  - `AckBeforeFsync`, `default` seed 6 (`CommittedEntryLost`): 5 faults, 63 runs.
  - `AckBeforeFsync`, `storm` (`max_events = 5,000`) seed 5 (`CommittedEntryLost`): 17 faults, 175 runs.
  - `VoteAmnesia`, `default` seed 26 (`TwoLeaders`): 46 faults, 999 runs (release CLI; exceeds the 30 s per-test debug timeout in `blood test`).
  - `VoteAmnesia`, `default` seed 37393 (`TwoLeaders`): 7 faults, 85 runs (used in the debug `blood test` suite).
  - `VoteAmnesia`, `storm` (`max_events = 5,000`) seed 274 (`TwoLeaders`): 25 faults, 437 runs.

  `AckBeforeFsync` fails locally and shrinks to a median of 6 faults in 126 runs. `VoteAmnesia` requires a crash during an election window late in a 20,000-event run; because fault identity is stable per link and epoch only (see [00 Overview](../spec/00-overview.md#where-this-specification-may-be-wrong)), removing earlier drops or reorders shifts link ordinals, leaving larger 1-minimal sets (32 to 66 faults when minimal) and causing 48/100 `VoteAmnesia` seeds to exhaust the 2,000-run budget.

  Settled CI thresholds (keeping `max_runs = 2,000`, `minimal = true`, and 1-minimality verified at the golden seeds): at most **20 faults** for `AckBeforeFsync` and at most **64 faults** for `VoteAmnesia`. Any future ordinal-retry shrink phase is tracked separately outside M3.

## References

- PRD section 2 (`shrink`), section 5 M3, section 6 shrinking risk.
- A. Zeller, R. Hildebrandt, "Simplifying and Isolating Failure-Inducing Input", IEEE TSE 2002.
