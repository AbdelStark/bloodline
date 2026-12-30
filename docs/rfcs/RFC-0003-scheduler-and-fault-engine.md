# RFC-0003: Scheduler and fault engine

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M2

## Summary

This RFC is the normative definition of a run. It fixes the queue order, the effect of each event, and the point at which each fault applies, precisely enough that the Blood engine and the Lean model produce the same bytes from the same input.

## Motivation

FR1 requires bit-exact replay and FR8 requires byte equality with Lean. Both fail if any ordering or rounding is left to the implementer. PRD section 2 lists the faults: latency, drops, duplication, reordering, symmetric and asymmetric partitions, crash and restart, clock jumps, and torn or reordered unsynced writes.

## Goals

- Two independent implementations written from this document produce identical event logs.
- One thread, no host services, no dependence on container iteration order.
- Each fault in the PRD has one defined point of application.

## Non-Goals

- Modelling CPU time, fsync latency or bandwidth. Handlers take zero virtual time.
- Byzantine behaviour, payload corruption, disk-full and I/O error faults.
- Dynamic membership.

## Proposed Design

### State

```blood
priv struct Entry { time: u64, seq: u64, event: Event }   // ordered by (time, seq)

priv enum Event {
    Epoch { e: u64 },
    Boot { node: u8 },
    Request { id: u32 },
    Deliver { to: u8, from: u8, msg: u64, payload: Vec<u8> },
    Timer { node: u8, timer: u8, gen: u32 },
    ArmCrash { node: u8, fault: u64, countdown: u32 },
    Jump { node: u8, fault: u64, amount: i64 },
}

priv struct NodeCore {
    up: bool, dead: bool,
    incarnation: u32,                  // 0 for the first boot
    boot_time: u64,
    armed: Option<Armed>,              // { fault: u64, countdown: u32 }
    drift_ppm: i64, wall_offset: i64,
    timer_gen: [u32; 8],
    link_seq: [u64; 8],                // sends to each peer, over the whole run
    fragment_seq: u64,                 // disk fragments, over the whole run
    rng: std.rand.Rng,
    files: [File; 4],                  // RFC-0004
}

priv struct World {
    now: u64, next_seq: u64, steps: u64, next_msg: u64,
    queue: std.BinaryHeap<std.Reverse<Entry>>,
    blocked: u64,                      // bit src*8+dst
    nodes: Vec<NodeCore>,
    current: u8,                       // node whose handler is running
}
```

`World` sits behind one internal service, `SimCore`. The public layers `SimNet`, `SimDisk`, `SimClock`, `SimRng` and `SimProbe` are thin adapters over it that act on `current`.

`push(time, event)` assigns `seq = next_seq`, then increments `next_seq`. INV-ORDER: `(time, seq)` is unique, so the pop order is total and does not depend on the heap implementation.

### Entry point

```blood
pub struct FiredFault { id: u64, epoch: u64 }    // epoch in which the Fault record was written

pub struct RunResult {
    violation: Option<Violation>,
    end: EndReason,                  // Budget | Violation | Quiescent
    steps: u64, records: u64, virtual_us: u64,
    faults: Vec<FiredFault>,         // in the order they fired
    trace_hash: u64,
    log: Vec<u8>,                    // empty unless requested
}

pub fn run(cfg: Config, seed: u64, filter: FaultFilter, keep_log: bool) -> RunResult
    needs { Protocol, Monitor, SimCore }
```

`Sim` is an exported layer bundle that provides `SimCore` and the layers `SimNet`, `SimDisk`, `SimClock`, `SimRng` and `SimProbe`. `run` resets the engine state before it starts. A caller writes:

```blood
provide { bloodline.Sim, MyProtocol(), bloodline.Builtin(set) } {
    bloodline.run(cfg, seed, bloodline.FaultFilter.All, false)
}
```

`SimCore` appears in the signature of `run` and is otherwise internal; protocols must not declare a need for it. `examples/` exports `run_protocol(cfg, seed, filter, keep_log) -> RunResult`, with no `needs`, which picks the layers for a bundled protocol from `cfg`. The CLI, benchmarks and wasm module call that.

### Initialisation

1. For each node in ascending order, compute drift. With `D = clock_drift_ppm`: if `D > 0` and the filter allows `Drift(node)`, `drift = below(draw(id, 0), 2D + 1) - D`, otherwise 0. If the drift is non-zero, record `Fault`.
2. `push(0, Epoch{0})`.
3. For each node in ascending order, `push(0, Boot{node})`.
4. If `client_interval_us > 0`, `push(client_interval_us, Request{0})`.

### Main loop

```
loop:
    if queue is empty:          end(Quiescent)
    if steps == max_events:     end(Budget)
    entry = pop; now = entry.time; steps += 1
    dispatch(entry.event)
    if a violation was recorded during dispatch: end(Violation)
```

Monitors see each record as it is appended. If one reports a violation, the `Violation` record is appended at once, directly after the record that caused it, and monitoring stops. The current handler runs to its end, including `crash(node)` if it is due, and may append more records. No other handler is called after it, not even for the remaining nodes of a `Request` ([RFC-0007](RFC-0007-online-monitors.md)).

### Dispatch

**`Epoch{e}`**

1. `blocked = 0`.
2. If `e > 0`, `nodes >= 2` and `fires(Partition(e), partition_ppm)`: `mask = 1 + below(draw(id,1), 2^nodes - 2)`, a non-empty proper subset. For every `src` in the mask and `dst` outside it, set `blocked[src][dst]`. Unless `chance(draw(id,2), partition_asym_ppm)`, also set `blocked[dst][src]`. Record `Fault`.
3. Record `Epoch{e, blocked}`.
4. If `e > 0`, for each node in ascending order:
   - if `fires(Crash(node,e), crash_ppm)`: `push(now + below(draw(id,1), epoch_us), ArmCrash{node, id, below(draw(id,2), 8)})`;
   - if `fires(ClockJump(node,e), clock_jump_ppm)`: `push(now + below(draw(id,1), epoch_us), Jump{node, id, below(draw(id,2), 2J + 1) - J})` with `J = clock_jump_max_us`.
5. `push(now + epoch_us, Epoch{e+1})`.

Epoch 0 has no partition, crash or jump, so a cluster can form.

**`ArmCrash`**: ignored if the node is down or already armed. If `countdown == 0`, `crash(node)` now. Otherwise the node is armed.

**`Jump`**: `wall_offset += amount`; record `Fault`. Applies even while the node is down.

**`Boot`**: `up = true`; `boot_time = now`; the node's stream is seeded for this incarnation; record `Boot`; call `Protocol.boot(node)`.

**`Deliver`**: if the node is down, record `Discard`. Otherwise record `Deliver` and call `on_message`.

**`Timer`**: ignored without a record if the node is down or `gen` is stale. Otherwise record `Timer` and call `on_timer`.

**`Request{id}`**: `arg = draw(RequestArg(id), 0)`. For each node in ascending order that is up, record `Request` and call `on_request(node, id, arg)`. Then `push(now + client_interval_us, Request{id+1})`. The client multicasts, so a run does not depend on client-side leader discovery. Each node sees each id at most once.

After each protocol call, if the node is `dead` or the call failed with `Crash`, run `crash(node)`.

### Crash point hook

`Net.send`, `Disk.write` and `Disk.fsync` begin with:

```
if dead: fail Crash
if armed: countdown -= 1; if countdown == 0: dead = true; fail Crash
```

The check precedes the effect (INV-BEFORE). A crash "after fsync but before send" is the crash at the send.

### `crash(node)`

1. `dead = true`. Record `Fault` for the arming identifier, then `Crash`.
2. For each file in ascending order, resolve pending fragments ([RFC-0004](RFC-0004-crash-consistent-disk.md#crash)).
3. Apply `Rollback` if it fires.
4. Call `Protocol.on_crash(node)`.
5. Increment every entry of `timer_gen`. Set `up = false`, `dead = false`, `armed = None`.
6. `incarnation += 1`. `push(now + 1 + below(draw(fault,3), downtime_max_us), Boot{node})`.

### `Net.send(src, dst, payload)`

1. Crash point hook.
2. `n = link_seq[dst]`, then increment it. `msg = next_msg`, then increment it. Record `Send`.
3. If `blocked[src][dst]`: record `Blocked`; return. Partitions act at send time, so messages already in flight still arrive.
4. If `fires(Drop(src,dst,n), drop_ppm)`: record `Fault`; return.
5. `delay = latency_min + below(draw(Latency(src,dst,n), 0), latency_max - latency_min + 1)`.
6. If `fires(Reorder(src,dst,n), reorder_ppm)`: `delay += 1 + below(draw(id,1), reorder_window_us)`; record `Fault`.
7. `push(now + delay, Deliver{..})`.
8. If `fires(Duplicate(src,dst,n), dup_ppm)`: record `Fault`; `push(now + latency_min + below(draw(id,1), latency_max - latency_min + 1), Deliver{..})` with the same `msg`.

### Clocks

With `t` global elapsed microseconds and `d` the drift of the node:

```
local(t)  = t + t*d/1_000_000        if d >= 0
          = t - t*|d|/1_000_000      if d < 0        (integer division, truncating)
mono_us   = local(now - boot_time)
wall_us   = 1_700_000_000_000_000 + local(now) + wall_offset
```

`set_timer(id, delay)` requires `delay <= 2^40`: increment `timer_gen[id]`; `real = max(1, ceil(delay * 1_000_000 / (1_000_000 + d)))`; `push(now + real, Timer{node, id, gen})`. `cancel_timer` only increments the generation. Rounding can make `mono_us` read up to 1 µs short of the requested deadline when a timer fires, so protocols must compare against the clock and re-arm.

`mono_us` restarts at zero on boot. Clock jumps affect only the wall clock.

### Configuration bounds

`Config.validate` rejects any config outside these bounds. They keep all arithmetic above inside `u64` and `i64`.

| Field | Bounds |
|---|---|
| `nodes` | 1 to 8; exactly 3 or 5 for Raft |
| `max_events` | 1 to 10,000,000 |
| `epoch_us` | 1,000 to 60,000,000 |
| `latency_min_us`, `latency_max_us` | 1 to 10,000,000, min not above max |
| every `*_ppm` probability | 0 to 1,000,000 |
| `clock_drift_ppm` | 0 to 100,000 |
| `reorder_window_us`, `downtime_max_us`, `clock_jump_max_us` | 1 to 60,000,000 |
| `client_interval_us` | 0, or 100 to 60,000,000 |
| `rollback_ppm` | must be 0 for Raft |

The simulation time cannot exceed `max_events * 60 s = 6 * 10^14` µs, and `6 * 10^14 * 100_000 = 6 * 10^19` would overflow `i64` and `u64`. The engine therefore also ends with `Budget` when `now` reaches `2^40` µs (12.7 days), which bounds the product by `1.1 * 10^17`.

### Determinism rules

| ID | Rule |
|---|---|
| DET-1 | No floats. |
| DET-2 | No iteration over `Map` or `Set` in `sim` or `check`. Lookup by key is allowed. |
| DET-3 | No `usize`-dependent values in state or log. Lengths are written as `u32` or `u64`. |
| DET-4 | No host service in `core/`. |
| DET-5 | One thread per run. Parallelism is across seeds. |

### Failure modes

| Failure | Response |
|---|---|
| Invalid config | `ConfigError` before the run starts |
| `next_seq`, `next_msg` or a generation overflows | Unreachable within `max_events`; checked arithmetic traps |
| Protocol trap | The run aborts with a trap. The CLI reports the seed and config being run. |
| Queue grows without bound | Bounded by `max_events` times the largest fan-out per handler; see [08-performance-budget](../spec/08-performance-budget.md) |

## Alternatives Considered

- **Tick-based time**, as in some storage simulators: every component advances one tick at a time. Simple, but idle time costs as much as busy time, which hurts simulated-hours per second. Rejected.
- **Random selection among runnable events**, ignoring time. Explores orderings aggressively, but loses the meaning of latency, leases and clock drift. Rejected.
- **Partitions evaluated at delivery.** Models a cable cut more literally. Rejected because the fault would act on messages sent in an earlier epoch, which blurs the grouping by epoch that the shrinker relies on.
- **A single client that finds the leader.** More realistic traffic, but adds retry logic to both the Blood and Lean implementations. Multicast also exercises two concurrent leaders directly.

## Drawbacks

- Zero-time handlers and fsyncs hide bugs that need an fsync to overlap other events on the same node.
- Partitions start and end only on epoch boundaries.
- At most one crash per node per epoch.

## Migration / Rollout

Lands after the Lean model of the same algorithm. Any later change to this document changes logs, so it needs a config version bump and regenerated golden hashes, in a pull request labelled `spec-change`.

## Testing Strategy

- Unit tests per dispatch arm on a scripted protocol, with expected logs written by hand.
- Boundary cases: `nodes = 1` (no partition is possible), `nodes = 8`, `latency_min == latency_max`, countdown 0 and 7, drift at both bounds, a timer re-armed inside its own handler.
- Metamorphic: a zero-fault config never records `Fault`; removing an id that never fires leaves the log unchanged.
- Repeat test: 1,000 seeds run twice in one process and once in a new process give equal hashes.
- Native against wasm32 on the shared seed set, comparing whole logs.
- Differential against Lean ([RFC-0012](RFC-0012-conformance-and-change-isolation.md)).

## Open Questions

None.

## References

- PRD section 2 (simulator), FR1, FR2; PRD section 6, determinism risk.
- J. Zhou et al., "FoundationDB: A Distributed Unbundled Transactional Key Value Store", SIGMOD 2021, section 4 on simulation.
