import Bloodline
open Bloodline

/-! Runs the reference engine for the seeds that the front page shows and writes their event logs in
the binary format of RFC-0006. Usage: `cd spec && lake env lean --run ../site/emit/Emit.lean DIR`. -/

/-- Seed, bug mode, and the event budget. The runs with a bug stop at their violation. Each of them
has a run of the correct protocol next to it. -/
def runs : List (UInt64 × UInt8 × UInt32) :=
  [(118, 2, 1500), (118, 0, 258), (99, 2, 1500), (99, 0, 279), (274, 1, 1500), (274, 0, 586)]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: Emit.lean DIR")
  IO.FS.createDirAll dir
  let mut index : List String := []
  for (seed, bug, budget) in runs do
    let config := { Config.profile .storm .raft with maxEvents := budget, bug }
    let run := Engine.run (Raft.protocol (Raft.RaftBug.fromUInt8 bug)) (Monitor.hook .raft) config seed .all
    let found := run.endReason == .violation
    if found != (bug != 0) then throw (IO.userError s!"seed {seed} with bug {bug} no longer ends as the page says")
    let header : Log.Header := { version := Log.logVersion, flags := 0, seed, config }
    let name := s!"seed-{seed}-bug-{bug}.log"
    let bytes := Log.encodeLog { header, records := run.records }
    IO.FS.writeBinFile (System.FilePath.mk dir / name) (ByteArray.mk bytes.toArray)
    index := index ++ [s!"\{\"file\": \"{name}\", \"seed\": {seed}, \"bug\": {bug}, \"steps\": {run.steps}, \"virtual_us\": {run.virtualUs}, \"hash\": \"{run.traceHash}\"}"]
  IO.FS.writeFile (System.FilePath.mk dir / "index.json") ("[\n  " ++ ",\n  ".intercalate index ++ "\n]\n")
