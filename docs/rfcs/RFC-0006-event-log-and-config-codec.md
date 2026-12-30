# RFC-0006: Event log, configuration codec and share links

- Status: Accepted
- Authors: AbdelStark
- Created: 2026-12-30
- Target milestone: v0.1 M1

## Summary

A run is described by an 80-byte configuration and a 64-bit seed, and recorded as a 96-byte header followed by fixed 32-byte records. The same configuration bytes appear in the log header, in the Lean emitter's input and, base64url-encoded, in share links. One codec serves every consumer.

## Motivation

FR1 and FR8 compare logs byte for byte, so the log needs one canonical encoding. PRD section 2 and the URL risk in section 6 require links that carry only the seed, schema version, protocol toggle and chaos parameters. The browser has to parse logs of hundreds of thousands of events quickly.

## Goals

- One byte layout, implemented in Blood, Lean and JavaScript, each in under about 150 lines.
- Random access by event index without parsing earlier records.
- A decoder that accepts exactly the valid encodings.

## Non-Goals

- Storing message or disk payloads. Records carry digests.
- Compression or long-term archival.

## Proposed Design

All integers are little-endian.

### Config, version 1, 80 bytes

| Offset | Type | Field | Offset | Type | Field |
|---|---|---|---|---|---|
| 0 | u8 | `version` = 1 | 40 | u32 | `partition_asym_ppm` |
| 1 | u8 | `protocol`: 1 Raft, 2 Vein, 3 Echo | 44 | u32 | `crash_ppm` |
| 2 | u8 | `bug`, see below | 48 | u32 | `downtime_max_us` |
| 3 | u8 | `nodes` | 52 | u32 | `clock_drift_ppm` |
| 4 | u32 | `max_events` | 56 | u32 | `clock_jump_ppm` |
| 8 | u32 | `epoch_us` | 60 | u32 | `clock_jump_max_us` |
| 12 | u32 | `latency_min_us` | 64 | u32 | `disk_lose_ppm` |
| 16 | u32 | `latency_max_us` | 68 | u32 | `disk_tear_ppm` |
| 20 | u32 | `drop_ppm` | 72 | u32 | `rollback_ppm` |
| 24 | u32 | `dup_ppm` | 76 | u32 | `client_interval_us` |
| 28 | u32 | `reorder_ppm` | | | |
| 32 | u32 | `reorder_window_us` | | | |
| 36 | u32 | `partition_ppm` | | | |

`bug` for Raft: 0 none, 1 `VoteAmnesia`, 2 `AckBeforeFsync`. For Vein: 0 none, 1 `IssueBeforeSync`. For Echo: 0 only. Echo is a conformance workload, defined in [RFC-0012](RFC-0012-conformance-and-change-isolation.md#echo-workload).

Every combination of bounded field values encodes to different bytes, and `decode(encode(c)) == c`. `decode` fails with a typed error:

```blood
pub enum ConfigError {
    Length { got: u64 },
    Version { got: u8 },
    UnknownProtocol { got: u8 },
    UnknownBug { protocol: u8, got: u8 },
    OutOfRange { offset: u8, value: u64 },     // names the field by byte offset
}
pub fn Config.encode(c: Config) -> [u8; 80]
pub fn Config.decode(bytes: [u8]) -> Config fails { ConfigError }
pub fn Config.validate(c: Config) fails { ConfigError }     // bounds in RFC-0003
```

### Named profiles

Presets are code constants, not part of the format:

| Profile | Purpose |
|---|---|
| `calm` | all `*_ppm` fault rates 0, `clock_drift_ppm = 0`, `reorder_window_us = 20_000` (20 ms), `clock_jump_max_us = 5_000_000` (5 s) |
| `default` | drop 1%, duplicate 0.5%, reorder 2% within 20 ms, partition 10% (30% asymmetric), crash 5%, drift up to 200 ppm, jumps 1% up to 5 s, lose 30%, tear 10%, rollback 0% |
| `storm` | drop 10%, duplicate 5%, reorder 20% within 50 ms, partition 30% (30% asymmetric), crash 20%, drift up to 10,000 ppm, jumps 10% up to 5 s, lose 50%, tear 30%, rollback 0% |

All three profiles use `version = 1`, `bug = 0`, default `nodes` per protocol (3 for Raft and Echo, 1 for Vein), epochs of 500 ms (`epoch_us = 500_000`), latency 1 to 10 ms (`1_000` to `10_000` µs), downtime up to 300 ms (`300_000` µs), one request per 20 ms (`20_000` µs), `rollback_ppm = 0`, and 20,000 events. Partition, crash and jump rates are per epoch. `max_events` can be raised without changing any earlier part of the log.

### Log header, 96 bytes

| Offset | Type | Field |
|---|---|---|
| 0 | 4 bytes | `"BLDL"` |
| 4 | u16 | log version = 1 |
| 6 | u16 | flags; bit 0 set when a fault filter was active, others zero |
| 8 | u64 | seed |
| 16 | 80 bytes | config |

### Record, 32 bytes

| Offset | Type | Field |
|---|---|---|
| 0 | u64 | `time_us` |
| 8 | u8 | `kind` |
| 9 | u8 | `node` |
| 10 | u8 | `peer`, 255 if none |
| 11 | u8 | `tag` |
| 12 | u32 | `aux` |
| 16 | u64 | `a` |
| 24 | u64 | `b` |

Unused fields are zero, except `peer`, and `node` where a record concerns no node; those are 255.

| Kind | Name | node | peer | tag | aux | a | b |
|---|---|---|---|---|---|---|---|
| 1 | `Epoch` | 255 | | | | epoch | blocked bits, `src*8+dst` |
| 2 | `Boot` | node | | | incarnation | | |
| 3 | `Crash` | node | | 0 idle, 1 at an operation | incarnation | | |
| 4 | `Send` | src | dst | | length | msg | payload digest |
| 5 | `Blocked` | src | dst | | | msg | |
| 6 | `Deliver` | dst | src | | length | msg | payload digest |
| 7 | `Discard` | dst | src | | | msg | |
| 8 | `Timer` | node | | timer id | | | |
| 9 | `Request` | node | | | | id | arg |
| 10 | `Write` | node | | file | length | offset | bytes digest |
| 11 | `Fsync` | node | | file | | file size | |
| 12 | `Fault` | node or 255 | dst or 255 | fault kind | | identifier | parameter |
| 13 | `Observe` | node | | observation tag | per RFC-0007 | per RFC-0007 | per RFC-0007 |
| 14 | `Violation` | node | | violation kind | per RFC-0007 | per RFC-0007 | per RFC-0007 |
| 15 | `DiskImage` | node | | file | | durable size | durable digest |
| 16 | `End` | 255 | | 0 budget, 1 violation, 2 quiescent | | steps | records before this one |

The `Fault` parameter `b`: extra delay for `Reorder`, delay of the copy for `Duplicate`, blocked bits for `Partition`, operation countdown for `Crash`, amount as two's complement for `ClockJump`, ordinal for `SectorLose`, prefix length for `SectorTear`, depth for `Rollback`, rate as two's complement for `Drift`, and 0 for `Drop`.

A run ends with one `DiskImage` per node and file, in ascending order, then `End`. Those records make the final disk state part of the byte comparison, as FR1 requires.

The *event index* of a record is its position after the header, starting at 0. It is the index reported with a violation.

### Digests and trace hash

Payload digests and the trace hash use FNV-1a, 64-bit (`std.hash.fnv1a`: offset basis 14695981039346656037, prime 1099511628211). Check value for `"123456789"`: 492395637191921148. The trace hash covers the whole log, header included, and is shown as 16 lowercase hex digits.

FNV-1a is not collision-resistant against an adversary. It is used because it takes three lines in each of three languages. CI gates compare full logs; the hash is for display and for the golden table.

### Share links

```
https://<site>/play/?seed=<decimal u64>&chaos=<base64url of the 80 config bytes, no padding>
```

`chaos` is always 107 characters. The version byte comes first in the payload, so a page can detect a link it does not understand before reading anything else. Parsing is strict: a missing or malformed parameter shows an error and runs nothing. JavaScript parses `seed` as `BigInt` and rejects values above 2^64 - 1.

A link encodes only the inputs, and a shrunk trace needs a fault list, so shrunk traces are shared as plan files through the CLI ([RFC-0008](RFC-0008-trace-shrinker.md#plan-file)).

### Compatibility

A link names inputs, and the meaning of those inputs is defined by the engine. The site shows the engine version. Any change to engine behaviour, reference protocols or either codec that changes a golden hash increments the config `version`. The site keeps serving the module for each released config version under `play/engine/v<N>/bloodline.wasm` and loads the one the link names.

### Failure modes

| Failure | Response |
|---|---|
| Truncated or extended log file | The reader rejects it: `(size - 96) % 32 != 0`, or the last record is not `End` |
| Unknown record kind | Reader error naming the event index |
| Config from a newer version | `ConfigError.Version`; the site says the link needs a newer engine |

## Alternatives Considered

- **JSON lines.** Readable, but needs canonical number and key formatting in three languages, and is about five times larger. The CLI prints JSON for people and tools; the comparison format stays binary.
- **Varint records.** Roughly half the size, but no random access, and three more decoders to get wrong.
- **BLAKE3 for the trace hash.** Available in Blood. Lean would need a full implementation for a value that no gate relies on.
- **Human-readable chaos strings**, such as `drop=1,dup=0.5`. Pleasant to edit by hand, but it adds a second parser and a canonicalisation problem. The page has sliders for that.

## Drawbacks

- 32 bytes per record: a run with 300,000 records is 9.6 MB in the browser.
- Links are opaque.
- Keeping old modules adds a few hundred kilobytes to the site per released config version.

## Migration / Rollout

The codec lands first in Lean (M1), then in Blood (M2), then in JavaScript (M5), each checked against the same fixtures in `conformance/fixtures/`.

## Testing Strategy

- Fixture: the `default` Raft profile, its 80 bytes in hex and its base64url form, checked in all three languages.
- Property: `decode(encode(c)) == c` over random valid configs; every single-byte mutation of a valid encoding either decodes to a different valid config or fails with `ConfigError`.
- Each `ConfigError` variant has a test; each field is tested at both bounds and one step outside them.
- One golden log containing every record kind, decoded by all three readers to the same table.
- Links: seeds 0 and 18446744073709551615 round-trip; 18446744073709551616, negative, hexadecimal and empty values are rejected.

## Open Questions

None.

## References

- PRD section 2 (visualizer), FR1, FR8; section 6, URL risk.
- RFC 4648 section 5, base64url.
