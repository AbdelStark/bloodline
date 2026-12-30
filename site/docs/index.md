# bloodline

bloodline tests distributed protocols in a simulator. The simulator decides every delay, lost message, crash and torn write, and it takes all of its decisions from one seed. The same seed gives the same run, always.

> [!WARNING]
> bloodline is pre-alpha. The simulator runs in Blood and as an executable model in Lean 4. Raft and Vein run only in the model so far. [Status](status.md) has the details.

## Why a simulator

Distributed systems fail on rare combinations: a slow disk, then a crash, then an election at the wrong moment. On real machines such a failure shows up once and does not come back. In a simulator you can try thousands of seeds, and every failure has an address.

## The three claims

1. **Purity is checked.** Protocol code cannot reach the clock, the network, the disk or a random source of the host. In Blood, the compiler refuses it.
2. **Crash paths are checked.** A power cut is a failure of the operation that it interrupts. If a write batch is open at that point, code that does not say what happens to it does not compile.
3. **The simulator has a reference.** An executable Lean model defines the event log, and the theorems are about that model.

The first two describe the Blood engine and wait for it. The third is there now.

## Where to go

| You want to | Read |
|---|---|
| Look at a failing run | [The recorder](https://abdelstark.github.io/bloodline/#recorder) |
| Understand what you see there | [Reading a recording](reading-a-recording.md) |
| Run the model | [Run the model](start.md) |
| Know what can go wrong in a run | [Faults and monitors](faults-and-monitors.md) |
| Know what is proven | [The Lean specification](lean-specification.md) |
| Look up a rule | [Specification](../../docs/spec/00-overview.md) |
