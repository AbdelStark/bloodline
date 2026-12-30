# Faults and profiles

bloodline injects ten classes of deterministic faults from a single 64-bit seed and an 80-byte configuration. This guide lists every fault class, every configuration field with its bounds, and the three named profiles.

## The ten fault classes

| Fault | Kind code | Scope | Effect |
|---|---|---|---|
| `Drop` | 1 | Per message | Message disappears and is never delivered |
| `Duplicate` | 2 | Per message | A second copy of the message is scheduled with extra delay |
| `Reorder` | 3 | Per message | Delivery is delayed within `reorder_window_us` so later messages overtake it |
| `Partition` | 4 | Per epoch | Directed links are blocked according to a 64-bit mask (`src * 8 + dst`) |
| `Crash` | 5 | Per epoch | Node loses power immediately or mid-operation and reboots after downtime |
| `ClockJump` | 6 | Per epoch | Node wall clock jumps forward or backward up to `clock_jump_max_us` |
| `SectorLose` | 7 | On crash | Unsynced written sectors are dropped before reboot |
| `SectorTear` | 8 | On crash | An unsynced sector keeps only a prefix of its written bytes |
| `Rollback` | 9 | On crash | Disk reverts to an older synced image (Vein only; forbidden on Raft) |
| `Drift` | 10 | Per epoch | Node clock runs faster or slower by up to `clock_drift_ppm` |

## Configuration fields and bounds

Every field of `Config` in `core/sim/config.blood` is validated by both the CLI and `bloodline.wasm`. Rates marked `ppm` are parts per million (`1_000_000` equals 100%).

| Offset | Field | Valid range | Meaning |
|---|---|---|---|
| 0 | `version` | `1` | Binary codec schema version |
| 1 | `protocol` | `1` (Raft), `2` (Vein), `3` (Echo) | Protocol under test |
| 2 | `bug` | Raft `0..2`, Vein `0..1`, Echo `0` | Planted bug selector (`0` is correct) |
| 3 | `nodes` | Raft `3` or `5`; Vein/Echo `1..8` | Number of simulated nodes |
| 4 | `max_events` | `1..10_000_000` | Maximum simulation steps before budget stop |
| 8 | `epoch_us` | `1_000..60_000_000` | Fault epoch duration in microseconds |
| 12 | `latency_min_us` | `1..10_000_000` | Minimum one-way network latency in microseconds |
| 16 | `latency_max_us` | `latency_min_us..10_000_000` | Maximum one-way network latency in microseconds |
| 20 | `drop_ppm` | `0..1_000_000` | Packet drop probability per send |
| 24 | `dup_ppm` | `0..1_000_000` | Packet duplication probability per send |
| 28 | `reorder_ppm` | `0..1_000_000` | Packet reorder probability per send |
| 32 | `reorder_window_us` | `1..60_000_000` | Maximum extra reorder delay in microseconds |
| 36 | `partition_ppm` | `0..1_000_000` | Partition probability per epoch |
| 40 | `partition_asym_ppm` | `0..1_000_000` | Probability a partition is asymmetric |
| 44 | `crash_ppm` | `0..1_000_000` | Node crash probability per epoch |
| 48 | `downtime_max_us` | `1..60_000_000` | Maximum node downtime before reboot in microseconds |
| 52 | `clock_drift_ppm` | `0..100_000` | Maximum clock drift rate in parts per million |
| 56 | `clock_jump_ppm` | `0..1_000_000` | Clock jump probability per epoch |
| 60 | `clock_jump_max_us` | `1..60_000_000` | Maximum wall clock jump magnitude in microseconds |
| 64 | `disk_lose_ppm` | `0..1_000_000` | Probability an unsynced sector is lost on crash |
| 68 | `disk_tear_ppm` | `0..1_000_000` | Probability an unsynced sector tears on crash |
| 72 | `rollback_ppm` | `0..1_000_000` (`0` on Raft) | Disk rollback probability on crash |
| 76 | `client_interval_us` | `0` or `100..60_000_000` | Interval between synthetic client requests (`0` disables) |

## Named profiles

Presets set all fault rates at once (`epoch_us = 500_000`, latency `1_000` to `10_000` us, `downtime_max_us = 300_000`, `client_interval_us = 20_000`, `max_events = 20_000`):

- `calm`: all fault rates and drift are `0`. Used to verify basic protocol liveness without chaos.
- `default`: 1% drop, 0.5% dup, 2% reorder (20 ms), 10% partition (30% asymmetric), 5% crash, 200 ppm drift, 1% clock jump, 30% sector lose, 10% sector tear, 0% rollback.
- `storm`: 10% drop, 5% dup, 20% reorder (50 ms), 30% partition (30% asymmetric), 20% crash, 10,000 ppm drift, 10% clock jump, 50% sector lose, 30% sector tear, 0% rollback.

Override any individual field on the CLI with `--set FIELD=VALUE` or pass an entire 107-character base64url config from a share link with `--chaos`:

```sh
blood run --release bloodline_cli.main -- replay --protocol raft --profile default --set drop_ppm=50000 --seed 7
blood run --release bloodline_cli.main -- replay --chaos AQEAAyBOAAAgoQcA6AMAABAnAAAQJwAAiBMAACBOAAAgTgAAoIYBAOCTBABQwwAA4JMEAMgAAAAQJwAAQEtMAOCTBACghgEAAAAAACBOAAA --seed 7
```

## Event log digests do not hide secrets

Payload digests and the trace hash use 64-bit FNV-1a (`RFC-0006`, requirement `RED-2`). FNV-1a is fast and easy to implement identically in Blood, Lean, and JavaScript, but it is not a cryptographic hash and does not conceal low-entropy inputs. Never feed real keys, passwords, or private user data into bloodline simulations or share links.
