# RFC-0015: Benchmarks and result schema

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M5

## Summary

`bench/` measures five things on fixed workloads and writes one versioned JSON document. Module size is a hard gate. Time measurements produce warnings, because shared CI runners are noisy.

## Motivation

PRD section 2 lists the metrics: simulated events per second, simulated hours per wall second, peak memory per node, shrink time on seeded bugs, and gzipped module size. FR9 requires fixed topologies, fault profiles and event budgets.

## Goals

- The same workload definition runs natively and under wasm.
- Two results are comparable when their workload identifiers match.

## Non-Goals

- Comparison with other simulators.
- Micro-benchmarks of library functions.

## Proposed Design

### Workloads

| ID | Protocol | Nodes | Profile | Events | Seeds |
|---|---|---|---|---|---|
| `raft3-calm` | Raft | 3 | `calm` | 200,000 | 1 to 10 |
| `raft3-default` | Raft | 3 | `default` | 200,000 | 1 to 10 |
| `raft5-storm` | Raft | 5 | `storm` | 200,000 | 1 to 10 |
| `vein1-storm` | Vein | 1 | `storm` | 200,000 | 1 to 10 |
| `shrink-vote-amnesia` | Raft | 3 | `default` | 20,000 | the golden seed |
| `shrink-ack-before-fsync` | Raft | 3 | `default` | 20,000 | the golden seed |

A sample is one pass over the workload's seeds. Each workload runs 3 discarded warm-up samples and 15 measured ones, single-threaded, with `keep_log = false`.

A change to a workload changes its ID.

### Metrics

| Metric | Definition |
|---|---|
| `events_per_sec` | steps divided by wall time |
| `sim_hours_per_sec` | virtual time divided by wall time, in hours |
| `peak_heap_bytes_per_node` | Native: largest live heap during a run, divided by nodes. Wasm: final linear memory size divided by nodes. The two are not comparable, and the `target` field separates them. |
| `shrink_ms` | wall time of one `shrink` call |
| `wasm_gzip_bytes` | size after `gzip -9` |

Native timing uses `std.perf.now_ns`. The built-in `blood bench` runner accepts only functions without `needs` and does not report virtual time, so `bench/` has its own `main`. Wasm timing uses `performance.now()` in Node.

### Result document

```json
{
  "schema": "bloodline.bench/1",
  "engine_version": "0.1.0",
  "commit": "<40 hex digits>",
  "toolchain": "0.0.28",
  "timestamp": "2026-12-30T12:00:00Z",
  "runner": { "os": "linux", "arch": "x86_64", "cpu": "<model>", "cores": 4, "ci": true },
  "results": [
    { "workload": "raft3-default", "target": "native", "metric": "events_per_sec",
      "unit": "1/s", "samples": 15, "median": 0, "q1": 0, "q3": 0,
      "trace_hash": "<combined hash of the workload>" }
  ]
}
```

Quartiles use linear interpolation between order statistics. `trace_hash` is FNV-1a over the per-seed trace hashes in order. It proves that two results measured the same work: a comparison across different hashes is refused.

`toolchain` is the compiler version. The runner record contains no host name or user name.

### Gates

| Check | Effect |
|---|---|
| `wasm_gzip_bytes` above 204,800 | Fails |
| Module size more than 10% above baseline | Warning |
| Median throughput more than 20% below baseline, with non-overlapping interquartile ranges | Warning in the job summary |
| Workload `trace_hash` differs from baseline | Warning that the baseline must be renewed |

The baseline is `bench/baseline.json`, updated by a dedicated pull request. The result of the latest build on the default branch is published with the site.

### Failure modes

| Failure | Response |
|---|---|
| A workload violates | The benchmark fails, since the correct protocols must pass |
| Baseline from a different CPU | Throughput comparison is skipped with a note |

## Alternatives Considered

- **Gate on throughput.** Shared runners vary by more than the regressions worth catching.
- **Count instructions instead of time.** `blood profile --compare` supports this and is far more stable. It is recommended for local work. It does not work under wasm and is not a figure readers can relate to.
- **Store a full history of results in the repository.** Artifacts and the baseline are enough for v0.1.

## Drawbacks

- Warnings are easy to ignore.
- Peak memory is measured differently on each target.

## Migration / Rollout

The size gate starts with the module in M2. The rest lands in M5.

## Testing Strategy

- Statistics on fixed vectors, including even counts and equal values.
- Schema fixture validated in Blood and JavaScript.
- Comparison logic on synthetic pairs: regression, noise, different hash, different CPU.
- Two consecutive benchmark runs give equal `trace_hash` values.

## Open Questions

None.

## References

- PRD section 2 (`bench/`), FR9, section 6 on noisy runners.
