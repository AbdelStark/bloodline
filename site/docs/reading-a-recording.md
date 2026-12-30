# Reading a recording

[The recorder on the front page](https://abdelstark.github.io/bloodline/#recorder) draws event logs. This page explains the drawing and the file behind it.

## The paper

Time runs from left to right. A vertical line marks each 100 ms of simulated time. That is not the time that the computation took.

| Mark | Meaning |
|---|---|
| Red disc | The seed. Everything to the right follows from it and the configuration |
| Pen line above a lane | The number of entries in that node's log |
| Thick base line | The node is the leader |
| Slanted line | A message, from the moment it was sent to the moment it arrived |
| Short stub | A message that a partition blocked |
| Bar across the lane, then a gap | The node crashed and is down |
| Open circle | The node started again |
| White label | A monitor found a violation, and the run ended |

Move the cursor with the slider, the buttons, the arrow keys or a click on the paper. The table shows the records around it.

## The recordings

| Seed | Planted bug | What the monitor finds |
|---|---|---|
| 118 | `AckBeforeFsync`: a follower confirms an entry before it is durable | `CommittedEntryLost` |
| 99 | The same | `CommittedEntryLost`, in another way |
| 274 | `VoteAmnesia`: a node forgets its vote when it crashes | `TwoLeaders` |

For each seed there is a second recording of Raft without the bug, for the same number of steps. It has no violation.

## The file

A recording is a header of 96 bytes and one record of 32 bytes for each event. The header holds the seed and the whole configuration. [RFC-0006](../../docs/rfcs/RFC-0006-event-log-and-config-codec.md) defines the format.

The page computes the trace hash from the bytes that it received and compares it with the one that the engine reported. The hash is FNV-1a. It finds accidents, and it does not protect against somebody who changes a file on purpose.

## Where the recordings come from

`site/emit/Emit.lean` runs the reference engine when the site is built. If one of the seeds no longer ends the way this page says, the build fails.
