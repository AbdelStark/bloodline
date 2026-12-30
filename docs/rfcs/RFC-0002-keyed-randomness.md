# RFC-0002: Keyed randomness and fault identity

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M1

## Summary

The simulator does not consume a random stream. Each decision is a pure function of the seed and a 64-bit identifier naming the decision: "the 17th message from node 0 to node 2 is dropped", "node 1 crashes in epoch 9". The identifier also names the fault for the shrinker, the event log and the Lean model.

## Motivation

PRD section 2 requires a run to collapse to one 64-bit seed, and requires a shrinker that removes individual faults. A sequential generator makes these conflict. Suppressing one dropped message changes how many draws are consumed, every later decision shifts, and the shrinker compares unrelated runs. FR8 adds a second pressure: the Lean and Blood implementations must agree on every draw. With a stream, agreement requires identical draw order everywhere, which is a large and fragile contract.

## Goals

- Suppressing a fault does not alter the value of any other draw.
- Two implementations agree if they agree on one short function and a table of identifiers.
- Integer arithmetic only, identical on native and wasm32.

## Non-Goals

- Cryptographic strength. Seeds are public.
- Compatibility with `std.Tape` replay tokens.

## Proposed Design

### Draw function

All arithmetic is modulo 2^64.

```blood
/// SplitMix64 finalizer.
fn mix(z: u64) -> u64 {
    let a = (z ^ (z >> 30)) * 13787848793156543929
    let b = (a ^ (a >> 27)) * 10723151780598845931
    b ^ (b >> 31)
}
const GAMMA: u64 = 11400714819323198485

pub fn draw(seed: u64, id: u64, lane: u64) -> u64 {
    let h0 = mix(seed + GAMMA)
    let h1 = mix((h0 ^ id) + GAMMA)
    mix((h1 ^ lane) + GAMMA)
}

/// Maps a draw into 0..n without a loop. Requires 1 <= n < 2^32.
pub fn below(x: u64, n: u64) -> u64 { ((x >> 32) * n) >> 32 }

/// True with probability ppm / 1_000_000.
pub fn chance(x: u64, ppm: u32) -> bool { below(x, 1_000_000) < ppm.to_u64() }
```

`mix` is `std.rand.splitmix_mix` and `GAMMA` is `std.rand.SPLITMIX_GAMMA`; the implementation calls those. The formula is restated because it is normative for this project, even if the library changes. In Blood, `draw` needs `@overflow(wrap)`, since arithmetic traps by default.

`lane` separates the values one decision needs. Lane 0 decides whether the fault fires. Lanes 1 and up give its parameters.

`below` has a bias of at most `n / 2^32`, under 0.03 percent for `n = 1_000_000`. It is preferred to rejection sampling because it uses exactly one draw.

### Identifier layout

```
bit 63      56 55      48 47      40 39                       0
   [  kind   ][   x     ][   y     ][          n              ]
```

`id(kind, x, y, n) = kind << 56 | x << 48 | y << 40 | n`, with `n < 2^40`.

Fault kinds, which the shrinker may suppress:

| Kind | Name | x | y | n | Lanes used |
|---|---|---|---|---|---|
| 1 | `Drop` | src | dst | send ordinal on the link | 0 fire |
| 2 | `Duplicate` | src | dst | send ordinal | 0 fire, 1 latency of the copy |
| 3 | `Reorder` | src | dst | send ordinal | 0 fire, 1 extra delay |
| 4 | `Partition` | 0 | 0 | epoch | 0 fire, 1 group mask, 2 asymmetric |
| 5 | `Crash` | node | 0 | epoch | 0 fire, 1 time offset, 2 operation countdown, 3 downtime |
| 6 | `ClockJump` | node | 0 | epoch | 0 fire, 1 time offset, 2 amount |
| 7 | `SectorLose` | node | 0 | fragment ordinal on the node | 0 fire |
| 8 | `SectorTear` | node | 0 | fragment ordinal | 0 fire, 1 prefix length |
| 9 | `Rollback` | node | 0 | incarnation | 0 fire, 1 depth |
| 10 | `Drift` | node | 0 | 0 | 0 rate |

Non-fault kinds, which are always active:

| Kind | Name | x | y | n | Lanes used |
|---|---|---|---|---|---|
| 32 | `Latency` | src | dst | send ordinal | 0 latency |
| 33 | `NodeRng` | node | 0 | incarnation | 0 stream seed |
| 34 | `RequestArg` | 0 | 0 | request id | 0 argument |

Kinds 11 to 31 are reserved for faults, 35 to 255 for non-faults. A kind is never reused with a different meaning. Changing this table requires a new config version ([RFC-0006](RFC-0006-event-log-and-config-codec.md)).

### Fault filter

```blood
/// `Only` holds a sorted list without duplicates.
pub enum FaultFilter { All, Only { ids: Vec<u64> } }

fn fires(run: Run, id: u64, ppm: u32) -> bool {
    ppm > 0 && chance(draw(run.seed, id, 0), ppm) && run.filter.allows(id)
}
```

The draw does not depend on the filter. A suppressed decision takes its healthy branch: deliver, no copy, no extra delay, no partition, no crash, no jump, keep the fragment, no rollback, zero drift.

### The protocol's own randomness

Each node incarnation gets a sequential SplitMix64 stream, `std.rand.seeded(draw(seed, id(NodeRng, node, 0, incarnation), 0))`. `Rng.next_u64` is `Rng.next` on that stream, and `Rng.below(n)` is `below(next, n)`. A stream is right here because the protocol decides how much it consumes. Restarting a node starts a new stream, so one node's crash does not disturb the draws of another.

### Invariants

| ID | Invariant |
|---|---|
| INV-KEYED | The value of `draw(seed, id, lane)` depends on nothing else. No module in `sim` holds a generator other than the per-incarnation streams. |
| INV-SUPPRESS | Suppressing fault `f` changes no draw. It can change which later identifiers are reached. |

### Test vectors

These values were computed by independent implementations in Blood, Lean and Python.

| seed | id | lane | `draw` | `below(draw, 1_000_000)` |
|---|---|---|---|---|
| 0 | 0 | 0 | 2558736989570252433 | 138709 |
| 1 | 0 | 0 | 12793040940332582595 | 693512 |
| 42 | 72057594037927936 | 0 | 6371920132254204598 | 345422 |
| 42 | 72057594037927936 | 1 | 3146991534126517238 | 170598 |
| 2^64 - 1 | 2^64 - 1 | 7 | 12554134599734587948 | 680561 |

## Alternatives Considered

- **One sequential stream.** The simplest option. Rejected for the shrinking and draw-order reasons above.
- **One stream per subsystem.** Limits the disturbance but does not remove it: dropping one message still shifts all later network draws.
- **`std.Tape` choice sequences.** Shrinks well in general and is already in the standard library. Rejected because a tape is a sequence, so removing a choice shifts its successors, and because the URL would have to carry the tape instead of a seed.
- **Generate the full fault schedule up front.** Gives stable identity for crashes and partitions. Rejected as the only mechanism because per-message faults depend on how many messages are sent.
- **ChaCha or BLAKE3 as the keyed function.** Better mixing, but more code to restate and prove about in Lean, for no benefit here.

## Drawbacks

- Three finalizer rounds per draw instead of one.
- Identity is stable per link and per epoch, not across arbitrary behaviour changes. If suppressing a drop causes one more retransmission, later ordinals on that link name different messages.

## Migration / Rollout

The draw function and both tables are part of config version 1. Any change requires version 2, and version 1 links then need the module that understood them ([RFC-0006](RFC-0006-event-log-and-config-codec.md#compatibility)).

## Testing Strategy

- The vectors above as unit tests in Blood (native and wasm32) and as `#guard` checks in Lean.
- Property: `id` is injective over its valid domain; `below(x, n) < n` for 10,000 random pairs and for `x = 2^64 - 1`.
- Statistical smoke test over fixed seeds: for `ppm` in 1,000, 50,000 and 500,000, the hit count over 1,000,000 consecutive `n` lies within five standard deviations. Fixed inputs make the test deterministic.
- INV-SUPPRESS: run one seed with `All` and with one id removed; the log prefix before the first use of that id is identical.

## Open Questions

None.

## References

- PRD section 2 (`Rng` effect, trace shrinker), FR1, FR8.
- G. Steele, D. Lea, C. Flood, "Fast Splittable Pseudorandom Number Generators", OOPSLA 2014.
- J. Salmon et al., "Parallel Random Numbers: As Easy as 1, 2, 3", SC 2011, for counter-based generation.
