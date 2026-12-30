# Integrating external libraries

External Blood libraries can run inside bloodline's deterministic simulator whenever their state transitions depend only on `bloodline`'s five services (`Net`, `Disk`, `Clock`, `Rng`, `Probe`) and keep `caps: []`.

## Stateful storage integration (`sanguine` and Vein)

Stateful hash-based signatures require monotonic one-time leaf indices: reusing a leaf index breaks security. bloodline models this recovery problem with the `Vein` protocol (`examples/vein.blood`), which maintains two redundant state files on `bloodline.Disk` and emits `IndexIssued` and `StatelessSigned` observations on `bloodline.Probe` so monitor `V7` (`IndexReused`) checks every run.

In v0.1.0, bloodline ships with `ReferenceVein` while real `sanguine` integration (`#65`, `OQ-3`) waits for `sanguine` to publish a Blood 0.0.28 `VeinState` package. Any external durable-state library follows the same adapter pattern: route all persistence through `bloodline.Disk` and report every issued index through `bloodline.Probe`.

```blood check
namespace guide_external_vein

/// Adapter sketch wrapping an external monotonic counter behind bloodline.Disk and bloodline.Probe.
pub layer CounterAdapter(): bloodline.Protocol needs {
    bloodline.Disk,
    bloodline.Probe,
} {
    fn boot(_node: bloodline.NodeId) fails { bloodline.Crash } {
        let _size = bloodline.Disk.size(0u8)
    }

    fn on_message(_node: bloodline.NodeId, _from: bloodline.NodeId, _payload: [u8]) fails { bloodline.Crash } {
    }

    fn on_timer(_node: bloodline.NodeId, _timer: bloodline.TimerId) fails { bloodline.Crash } {
    }

    fn on_crash(_node: bloodline.NodeId) {
    }

    fn on_request(_node: bloodline.NodeId, id: u32, _arg: u64) fails { bloodline.Crash } {
        let off = bloodline.Disk.size(0u8)
        let idx = off / 8u64
        let buf: [u8; 8] = [0u8; 8]
        for i in 0u64..8u64 {
            buf[i] = ((idx >> (i * 8u64)) & 0xFFu64).to_u8()
        }
        // Sync before emitting IndexIssued so a crash before fsync cannot cause reuse.
        bloodline.Disk.write(0u8, off, buf)?
        bloodline.Disk.fsync(0u8)?
        bloodline.Probe.emit(bloodline.Observation.IndexIssued {
            id,
            index: idx,
        })
    }
}
```

## Seeded sampling integration (`bloodtorch` sketch)

Note: `bloodtorch` does not yet have a published Blood 0.0.28 release. The snippet below is a sketch against its product description rather than a compiled dependency.

A tensor or sampling library that needs reproducible random draws under simulation routes its randomness through `bloodline.Rng` instead of host entropy:

```text
// Sketch: seeded token sampler over bloodline.Rng (not compiled until bloodtorch releases)
fn sample_bucket(logits_len: u64) -> u64 needs { bloodline.Rng } {
    bloodline.Rng.below(logits_len)
}
```

Because `bloodline.Rng` draws strictly from the simulation seed (`RFC-0002`), every sampled index replays identically across native and WebAssembly builds.

## Rules for external packages under test

1. Keep `caps: []` in the adapter package so the compiler rejects ambient clock, filesystem, network, or random access.
2. Never pass real cryptographic keys or private data into simulation runs (event log digests use FNV-1a and do not hide secrets).
3. Pair every clean safety test with a planted-bug twin that proves your monitor detects the failure mode.

See [Writing a protocol](writing-a-protocol.md) and [RFC-0010](../rfcs/RFC-0010-vein-recovery.md) for the full Vein recovery specification.
