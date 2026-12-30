# RFC-0001: Effect boundary, protocol interface and package capabilities

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M2

## Summary

Protocol code reaches the outside world only through five Blood services: `Net`, `Disk`, `Clock`, `Rng` and `Probe`. A protocol is itself a service, `Protocol`, whose methods the engine calls once per event and which run to completion. Every `Net` and mutating `Disk` operation can fail with `Crash`, which is how a simulated power loss unwinds protocol code. Purity is enforced by the compiler through package capabilities, not by convention.

## Motivation

PRD section 2 asks for an effect-based boundary, and FR2 forbids ambient clock, filesystem, socket and PRNG access. The PRD writes these as effect rows, `/ {Net, Disk, Clock, Rng}`, and assumes algebraic effect handlers. Blood 0.0.28 does not have that feature. It has:

- `service` declarations, implemented by `layer`s and installed with `provide { .. }`;
- `needs { .. }` and `fails { .. }` clauses on function signatures;
- no handler resumption, so a handler cannot capture the rest of a computation and run it later;
- traits that are strictly pure: a trait method with a `needs` clause is refused (`old_syntax`).

This RFC maps the PRD's intent onto what exists. Two scenarios drive the design:

1. A Raft author writes one implementation and runs it under the simulator, in the browser, and against real files and a real clock, without edits.
2. A power loss lands between a write and its fsync, in the middle of a handler. Control must leave the handler at that point, and everything the handler held must be disposed of deliberately.

## Goals

- One protocol source runs under simulated and live layers with no edits.
- Ambient host access from `core/` or `examples/` fails `blood check`.
- A crash can surface at every externally visible operation.
- The same control flow works on `wasm32-unknown-unknown`, which has one thread and no fibers.

## Non-Goals

- Blocking or `async`-style protocol code.
- Production network drivers (PRD section 2, out of scope).
- Simulating programs written against `std.sys.Fs` or `std.sys.Net`. `std.sim` already does that.

## Proposed Design

### Base types

```blood
namespace bloodline

pub type NodeId = u8 where self < 8
pub type FileId = u8 where self < 4
pub type TimerId = u8 where self < 8

/// The running incarnation of this node has lost power. Never raised by live layers.
@derive(Copy, Eq, Show) pub struct Crash { node: u8, incarnation: u32 }
```

All durations and instants are `u64` microseconds. No float type appears in `core/` or `examples/`.

### Services

```blood
pub service Net {
    /// Queues one datagram. Success does not imply delivery.
    /// Requires `to` to be a different node and `payload.len() <= 65_535`.
    fn send(to: NodeId, payload: [u8]) fails { Crash }
}

pub service Disk {
    /// Buffered write. Extends the file with zeros if `offset` is past its end.
    fn write(file: FileId, offset: u64, bytes: [u8]) fails { Crash }
    /// Makes every earlier write to `file` durable before returning.
    fn fsync(file: FileId) fails { Crash }
    /// Reads the volatile image; short at end of file.
    fn read(file: FileId, offset: u64, len: u64) -> Vec<u8>
    fn size(file: FileId) -> u64
}

pub service Clock {
    /// Node-local time since this incarnation booted. Subject to drift, never to jumps.
    fn mono_us() -> u64
    /// Node-local wall time in Unix microseconds. Subject to drift and jumps.
    fn wall_us() -> u64
    /// Arms `timer` to fire once after `delay_us` of node-local time, replacing any earlier arming.
    fn set_timer(timer: TimerId, delay_us: u64)
    fn cancel_timer(timer: TimerId)
}

pub service Rng {
    fn next_u64() -> u64
    /// Uniform in `0..n`. Requires `1 <= n < 2^32`.
    fn below(n: u64) -> u64
}

/// Observation channel for monitors and the event log. Has no effect on behaviour.
pub service Probe { fn emit(o: Observation) }
```

`Observation` is defined in [RFC-0007](RFC-0007-online-monitors.md#observations).

`read`, `size`, `Clock`, `Rng` and `Probe` do not fail. A crash between two of these calls cannot be told apart, from outside the node, from a crash at the next `Net.send`, `Disk.write` or `Disk.fsync`, or at the end of the handler. Crash points on the three visible operations therefore cover every observable crash position.

### Protocol interface

```blood
pub service Protocol {
    fn boot(node: NodeId) fails { Crash }
    fn on_message(node: NodeId, from: NodeId, payload: [u8]) fails { Crash }
    fn on_timer(node: NodeId, timer: TimerId) fails { Crash }
    fn on_request(node: NodeId, id: u32, arg: u64) fails { Crash }
    /// Consumes all in-memory state of `node`, including linear tokens. Cannot fail.
    fn on_crash(node: NodeId)
}
```

Receiving is a callback, `on_message`, and not a blocking `Net.recv`. On wasm32 a receive that waits for a later task never returns, so a blocking interface could not meet FR1 there.

A protocol is a layer. It declares exactly the services it uses:

```blood
pub layer Raft(bug: RaftBug): Protocol needs { Net, Disk, Clock, Rng, Probe } { .. }
```

The layer owns one slot per node, `Shared<Mutex<Option<NodeState>>>`. Each method takes the state out of its slot, calls a plain function `fn NodeState.step(mut n: NodeState, ..) needs { .. } fails { Crash }`, and puts the state back, on success and on `Crash` alike. The lock is never held while protocol logic runs. `on_crash` takes the state and consumes it. The layer registers `defer` to free its slots through `Shared.release_mutex_with`, which consumes any remaining state.

### Crash semantics seen by protocol code

| ID | Invariant |
|---|---|
| INV-DEAD | After an operation fails with `Crash`, every later `Net` or mutating `Disk` call by that incarnation also fails with `Crash` and has no effect. |
| INV-BEFORE | An operation that fails with `Crash` has had no effect. |
| INV-ONCE | The engine calls `on_crash` exactly once per incarnation that ends in a crash, before the next `boot`. |

A protocol that catches `Crash` and returns normally gains nothing: the engine checks the dead flag after every call.

### Packages and capabilities

| Directory | Package | `caps` | `ffi` | Contents |
|---|---|---|---|---|
| `core/` | `bloodline` | `[]` | none | `effects`, `sim`, `check`, `shrink` |
| `examples/` | `bloodline_examples` | `[]` | none | `raft`, `vein`, `echo` |
| `wasm/` | `bloodline_wasm` | `[]` | `symbols: ["bl_*"]` | exported functions only |
| `live/` | `bloodline_live` | `[.Fs, .Clock, .Random]` | none | loopback adapters |
| `cli/` | `bloodline_cli` | `[.Fs, .Stdio, .Env, .Scheduler]` | none | command line |
| `bench/` | `bloodline_bench` | `[.Fs, .Stdio]` | none | benchmark runner |

With `caps: []`, providing `std.sys.Clock.Live` or `std.Unsafe` is refused with `service_wiring`. One gap remains: `caps` does not stop a function from declaring `needs { std.sys.Clock }` and receiving it from a caller. A source gate closes it by rejecting `std.sys.`, `std.os.`, `std.Unsafe`, `extern service`, `f32` and `f64` anywhere in `core/` and `examples/` ([RFC-0012](RFC-0012-conformance-and-change-isolation.md#source-gates)).

`@export` requires an `ffi` entry in the exporting package's manifest even though no C code is involved. Exports therefore live alone in `wasm/`, which keeps `core/` free of any `ffi` field and satisfies FR6.

### Live adapters

`live/` provides one layer per service, for smoke tests only:

| Service | Live layer |
|---|---|
| `Net` | in-process FIFO queue between the nodes of one process |
| `Disk` | one file per `(node, file)` under a caller-supplied directory; `fsync` uses `std.os.SyncMode.Stable` |
| `Clock` | `std.sys.Clock`, with timers kept in a heap by the adapter's loop |
| `Rng` | `std.sys.Random` |
| `Probe` | discards |

They never raise `Crash`. A host I/O error stops the smoke run and is reported by the adapter's loop, because the protocol interface has no I/O error type.

### Failure modes

| Failure | Response |
|---|---|
| Protocol sends to itself or sends an oversized payload | `requires_violation` trap: a bug in the protocol |
| Protocol calls `Net` or `Disk` inside `on_crash` | Refused as `unhandled_failure`, since `on_crash` has no `fails { Crash }`. If the protocol catches the failure instead, INV-DEAD applies: the call has no effect. |
| Protocol catches `Crash` and carries on | INV-DEAD: no effect; the engine crashes the node anyway |
| Handler does not return | Not detected in-process. The CI job timeout applies. |

## Alternatives Considered

- **Build on `std.sim.SimHost`.** Blood ships a deterministic host with a simulated filesystem, network and clock, driven by one `std.Tape`. It suits testing programs written against `std.sys`. It is rejected as the foundation for three reasons. Its filesystem alone is about 4,000 lines of inode, rename and barrier semantics that the Lean model would have to reproduce byte for byte. It lives in a pre-1.0 standard library, so a compiler upgrade could silently change what a seed means. Its faults come from one sequential stream of draws, which works against the stable fault identity the shrinker needs ([RFC-0002](RFC-0002-keyed-randomness.md)).
- **Tasks and channels, one fiber per node.** This reads more naturally than callbacks. Deterministic fibers run only in Blood's test VM. Native deterministic forks run inline, and wasm32 has no fibers. Rejected because FR1 requires both targets.
- **A `Protocol` trait with generic node state.** Statically dispatched and simpler. Rejected by the compiler: trait methods cannot declare `needs`.
- **Return a list of commands from a pure step function.** The common sans-I/O design, and the easiest to model. Rejected because the crash point between a write and its fsync would exist only in the interpreter of the command list. Protocol code would hold no live tokens at that point, and FR4 would have nothing to check.

## Drawbacks

- Protocol authors write event handlers and explicit state machines.
- Protocol state sits behind a mutex that is never contended. A prototype measured the full path, including these locks, at about 14 million trivial handler calls per second natively, so the cost is accepted.
- `Probe` is visible in protocol signatures although it does nothing in production.

## Migration / Rollout

First code in the repository, so nothing migrates. Adding a method to `Protocol` or an operation to a service is a breaking change under the policy in [09-release-and-versioning](../spec/09-release-and-versioning.md).

## Testing Strategy

- `effects_tests`: a toy protocol crashed at operation `k` for every `k` from 0 to its operation count. Assert INV-DEAD, INV-BEFORE and INV-ONCE.
- Compile-fail: a `core` function that provides `std.sys.Clock.Live`; one that provides `std.Unsafe`; a call to `Net.send` without `fails { Crash }`; a call to `Net.send` in a function without `needs { Net }`.
- Live smoke: three Raft nodes commit 100 requests on `live/` layers in a temporary directory, then restart from the same files and recover the same log.
- The same smoke test under `sim` with a zero-fault profile.

## Open Questions

None.

## References

- PRD sections 2 and 4, FR2, FR6.
- Blood 0.0.28 guide cards: `effects`, `concurrency`, `packages`, `ffi`.
- [RFC-0003](RFC-0003-scheduler-and-fault-engine.md), [RFC-0005](RFC-0005-linear-tokens-and-wal.md).
