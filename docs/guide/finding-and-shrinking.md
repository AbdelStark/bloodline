# Finding and shrinking failures

bloodline separates finding a failing seed from minimizing its cause. Once a campaign finds a violation, the four-phase shrinker strips away irrelevant faults and writes a replayable JSON plan file.

## Running seed campaigns

Use `bloodline run` to sweep a contiguous range of seeds in parallel:

```sh
blood run --release bloodline_cli.main -- run --protocol raft --profile storm --seeds 1:1000 --workers 4
```

By default, `run` stops on the first failing seed and exits `10`. Pass `--keep-going` to scan the entire range and report all failing seeds. Pass `--json` for machine-readable output.

Every safety campaign also checks vacuity: a test suite that expects zero violations must have a twin that proves the monitors catch real failures. In bloodline, `ack-before-fsync` (`CommittedEntryLost`), `vote-amnesia` (`TwoLeaders`), and `issue-before-sync` (`IndexReused`) serve as those twins.

## Four-phase shrinking

When `bloodline shrink` receives a failing seed, it first replays the seed to confirm the violation and record every fault that fired. It then runs four deterministic phases while requiring the exact same violation kind to persist:

1. **Prefix binary search**: reduces `max_events` to the shortest prefix that still triggers the violation.
2. **Epoch bisection**: disables whole fault epochs to drop unrelated early or late chaos.
3. **Delta debugging (ddmin)**: removes subsets of individual fired faults in shrinking chunks.
4. **1-minimal verification**: tests removing each remaining fault one by one. If no single fault can be removed without losing the violation, the plan is marked `minimal: true`.

```sh
blood run --release bloodline_cli.main -- shrink --protocol raft --profile default --bug vote-amnesia --seed 37393 --out /tmp/vote-amnesia.plan.json
```

## Measured shrink quality (OQ-2)

Measured across 100 failing seeds per Raft bug mode on the `default` profile with Blood 0.0.28 release builds (`RFC-0008`):

- `ack-before-fsync`: median 5 remaining faults (p95: 13), median 60 shrink runs (p95: 251), 100% `minimal: true`. CI gate ceiling: `<= 20` remaining faults and `<= 2,000` runs.
- `vote-amnesia`: median 9 remaining faults (p95: 57), median 166 shrink runs (p95: 1,105), 100% `minimal: true`. CI gate ceiling: `<= 64` remaining faults and `<= 2,000` runs.

## Plan file format and replay

A plan file (`schema: "bloodline.plan/1"`) stores the decimal string `seed`, the 107-character `chaos` config, the exact list of kept fault identifiers, the expected violation kind, and the expected 16-character `trace_hash`. Replay any plan with:

```sh
blood run --release bloodline_cli.main -- replay --plan /tmp/vote-amnesia.plan.json
```

Exit code `10` confirms that the plan reproduced the expected violation and matched `trace_hash`. Exit code `11` signals nondeterminism or a hash mismatch. Plans are shared as files through the CLI rather than browser URLs.

See [RFC-0008](../rfcs/RFC-0008-trace-shrinker.md) for the full shrinker algorithm and plan schema.
