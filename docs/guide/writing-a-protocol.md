# Writing a protocol

Protocols under bloodline declare `caps: []` in their package manifest and interact with the outside world only through five deterministic services: `Net`, `Disk`, `Clock`, `Rng`, and `Probe`. Because protocol code never touches ambient host I/O, the exact same layer runs inside the deterministic simulator and on real loopback adapters.

## The five services

| Service | Purpose |
|---|---|
| `bloodline.Net` | Send bytes to a peer node id |
| `bloodline.Disk` | Read, write, sync, and query fixed per-node files |
| `bloodline.Clock` | Read monotonic and wall microseconds, and arm or cancel timers |
| `bloodline.Rng` | Draw deterministic integers from the run seed |
| `bloodline.Probe` | Emit structured `Observation` events for safety monitors |

Every handler on `bloodline.Protocol` declares `fails { bloodline.Crash }`. A power cut interrupts a `Disk.write` or `Disk.fsync` call by failing with `Crash`.

## A minimal protocol with crash-safe WAL commits

The example below implements a small `PingLog` protocol. On each client request it appends a record through a linear `WalBatch`, commits it durably with `WalBatch.commit`, broadcasts a message to peers, and emits a `RequestAcked` observation. Because `WalBatch` is linear, the compiler refuses any path that drops an open batch without committing or discarding it.

```blood check
namespace guide_ping

/// Minimal deterministic protocol using all five bloodline services and a linear WalBatch.
pub layer PingLog(node_count: u8): bloodline.Protocol needs {
    bloodline.Net,
    bloodline.Disk,
    bloodline.Clock,
    bloodline.Rng,
    bloodline.Probe,
} {
    fn boot(_node: bloodline.NodeId) fails { bloodline.Crash } {
        let jitter = bloodline.Rng.below(5_000u64)
        bloodline.Clock.set_timer(0u8, 10_000u64 + jitter)
    }

    fn on_message(_node: bloodline.NodeId, _from: bloodline.NodeId, _payload: [u8]) fails { bloodline.Crash } {
    }

    fn on_timer(_node: bloodline.NodeId, timer: bloodline.TimerId) fails { bloodline.Crash } {
        if timer == 0u8 {
            bloodline.Clock.set_timer(0u8, 10_000u64)
        }
    }

    fn on_crash(_node: bloodline.NodeId) {
    }

    fn on_request(node: bloodline.NodeId, id: u32, _arg: u64) fails { bloodline.Crash } {
        let recovered = bloodline.Wal.open(0u8)?
        let wal = recovered.wal
        let batch = bloodline.WalBatch.begin()
        let entry: [u8; 4] = [
            (id & 0xFFu32).to_u8(),
            ((id >> 8u32) & 0xFFu32).to_u8(),
            ((id >> 16u32) & 0xFFu32).to_u8(),
            ((id >> 24u32) & 0xFFu32).to_u8(),
        ]
        bloodline.WalBatch.add(mut batch, entry)
        bloodline.WalBatch.commit(move batch, mut wal)?

        for peer in 0u8..node_count {
            if peer <= 7u8 && peer != node {
                bloodline.Net.send(peer, entry)?
            }
        }
        bloodline.Probe.emit(bloodline.Observation.RequestAcked {
            id,
            index: 1u64,
        })
    }
}
```

If `Disk.write` or `Disk.fsync` fails with `Crash` inside `WalBatch.commit`, the batch is already consumed by `move batch`, so no half-open batch can leak across a crash boundary. If your protocol decides to abort before calling `commit`, call `bloodline.WalBatch.discard(move batch)`.

## Writing a custom safety monitor

Built-in monitors check Raft (`MonitorSet.raft()`) and Vein (`MonitorSet.vein()`). You can also write a custom `bloodline.Monitor` layer that inspects every `LogRecord` as the simulator appends it and returns `Option.Some(Violation)` on the first bad state:

```blood check
namespace guide_monitor

/// Custom monitor that flags any observation emitted with term zero on LeaderElected.
pub layer NoZeroTermLeader(): bloodline.Monitor {
    fn observe(r: bloodline.LogRecord) -> Option<bloodline.Violation> {
        if r.kind == bloodline.RecordKind.Observe && r.tag == 1u8 && r.aux == 0u32 {
            return Option.Some(bloodline.Violation {
                kind: bloodline.ViolationKind.MalformedObservation,
                node: r.node,
                aux: r.aux,
                a: r.a,
                b: r.b,
            })
        }
        Option.None<bloodline.Violation>
    }
}
```

## Running under simulation and live adapters

Pass your protocol layer into `bloodline.run` with any `Config` and 64-bit seed to fuzz under full fault injection. To run the same layer against real loopback TCP sockets and real disk files on your machine, provide the layers from `bloodline_live` (`LoopbackNet`, `RealDisk`, `RealClock`, `RealRng`, `DiscardProbe`) instead of the simulator layers. No protocol code changes between the two environments.

See [RFC-0001](../rfcs/RFC-0001-effect-boundary.md) and [RFC-0005](../rfcs/RFC-0005-linear-tokens-and-wal.md) for the complete service and token contracts.
