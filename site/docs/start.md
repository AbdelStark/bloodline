# Run the model

There is no release and no command line yet. What you can run is the reference engine in Lean.

## Build it

You need [elan](https://github.com/leanprover/elan), which installs the version of Lean that the project pins.

```sh
git clone https://github.com/AbdelStark/bloodline
cd bloodline/spec
lake build
```

## Look for a violation

Save this as `Hunt.lean` in `spec/`. It runs a Raft cluster of three nodes with a planted bug, under the storm profile, and prints the seeds that break it.

```lean
import Bloodline
open Bloodline

def main : IO Unit := do
  for s in [0:200] do
    let config := { Config.profile .storm .raft with maxEvents := 1500, bug := 2 }
    let run := Engine.run (Raft.protocol .ackBeforeFsync) (Monitor.hook .raft) config s.toUInt64 .all
    if run.endReason == .violation then
      IO.println s!"seed {s}: violation after {run.steps} steps"
```

```sh
lake env lean --run Hunt.lean
```

Seed 118 is one of the results. Run the program again, and the list is the same.

Set `bug := 0` and use `Raft.protocol .none` to run the protocol as specified. No violation in a few hundred seeds does not prove that there is none. It means that these seeds found none.

## Make the recordings of this site

```sh
cd spec
lake env lean --run ../site/emit/Emit.lean ../site/emit/out
cd ..
node site/build.mjs --serve
```

## Check the workspace

The Blood packages have only their first lines. The gates already work on them.

```sh
blood check
blood test
node conformance/gates.mjs
```
