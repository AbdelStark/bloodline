import Bloodline

open Bloodline.Bits
open Bloodline.Config
open Bloodline.Engine
open Bloodline.Log
open Bloodline.Monitor
open Bloodline.Random

namespace Bloodline.Cli

private def parseU64Decimal (s : String) : Option UInt64 :=
  if s.isEmpty then none
  else
    let rec go (cs : List Char) (acc : Nat) : Option UInt64 :=
      match cs with
      | [] => if acc < 2 ^ 64 then some acc.toUInt64 else none
      | c :: rest =>
          if '0' ≤ c && c ≤ '9' then
            let d := c.toNat - '0'.toNat
            let next := acc * 10 + d
            if next < 2 ^ 64 then go rest next else none
          else
            none
    go s.toList 0

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseU64Hex (s : String) : Option UInt64 :=
  if s.isEmpty || s.length > 16 then none
  else
    let rec go (cs : List Char) (acc : Nat) : Option UInt64 :=
      match cs with
      | [] => if acc < 2 ^ 64 then some acc.toUInt64 else none
      | c :: rest =>
          match hexDigitVal c with
          | some d => go rest (acc * 16 + d)
          | none => none
    go s.toList 0

private def parseU64 (s : String) : Option UInt64 :=
  if s.startsWith "0x" || s.startsWith "0X" then
    parseU64Hex (s.drop 2).toString
  else
    parseU64Decimal s

private def parseOnlyFilter (s : String) : Except String FaultFilter :=
  if s.isEmpty then
    .ok (.only [])
  else
    let parts := s.splitOn ","
    let rec go (ps : List String) (acc : List UInt64) : Except String (List UInt64) :=
      match ps with
      | [] => .ok acc.reverse
      | p :: rest =>
          match parseU64 p.trimAscii.toString with
          | some id => go rest (id :: acc)
          | none => .error s!"invalid fault id in --only: '{p}'"
    match go parts [] with
    | .ok ids => .ok (.only ids)
    | .error e => .error e

private def runForConfig (cfg : Config) (seed : UInt64) (filter : FaultFilter) :
    Except String RunOutput :=
  if cfg.protocol == 1 then
    match cfg.bug with
    | 0 => .ok (Engine.run (Bloodline.Raft.protocol .none) (Monitor.hook .raft) cfg seed filter)
    | 1 => .ok (Engine.run (Bloodline.Raft.protocol .voteAmnesia) (Monitor.hook .raft) cfg seed filter)
    | 2 => .ok (Engine.run (Bloodline.Raft.protocol .ackBeforeFsync) (Monitor.hook .raft) cfg seed filter)
    | b => .error s!"unknown raft bug code: {b}"
  else if cfg.protocol == 2 then
    match cfg.bug with
    | 0 => .ok (Engine.run (Bloodline.Vein.protocol .none) (Monitor.hook .vein) cfg seed filter)
    | 1 => .ok (Engine.run (Bloodline.Vein.protocol .issueBeforeSync) (Monitor.hook .vein) cfg seed filter)
    | b => .error s!"unknown vein bug code: {b}"
  else if cfg.protocol == 3 then
    match cfg.bug with
    | 0 => .ok (Engine.run Bloodline.Echo.protocol (Monitor.hook .none) cfg seed filter)
    | b => .error s!"unknown echo bug code: {b}"
  else
    .error s!"unknown protocol code: {cfg.protocol}"

private def endReasonStr : EndReason → String
  | .budget => "budget"
  | .quiescent => "quiescent"
  | .violation => "violation"

private def violationKindOf (out : RunOutput) : UInt8 :=
  match out.records.find? (fun r => r.kind == .violation) with
  | some r => r.tag
  | none => 0

private def formatConfigError : ConfigError → String
  | .length got => s!"invalid config length: expected 80 bytes, got {got}"
  | .version got => s!"unsupported config version: {got}"
  | .unknownProtocol got => s!"unknown protocol: {got}"
  | .unknownBug p b => s!"unknown bug {b} for protocol {p}"
  | .outOfRange off val => s!"config field at offset {off} out of range: {val}"

private structure TraceArgs where
  seed   : Option UInt64 := none
  config : Option String := none
  out    : Option String := none
  only   : Option String := none

private def parseTraceArgs (args : List String) : Except String TraceArgs :=
  let rec go (rem : List String) (acc : TraceArgs) : Except String TraceArgs :=
    match rem with
    | [] => .ok acc
    | "--seed" :: v :: rest =>
        if acc.seed.isSome then .error "duplicate --seed flag"
        else match parseU64Decimal v with
          | some n => go rest { acc with seed := some n }
          | none => .error s!"invalid --seed value: '{v}'"
    | "--config" :: v :: rest =>
        if acc.config.isSome then .error "duplicate --config flag"
        else go rest { acc with config := some v }
    | "--out" :: v :: rest =>
        if acc.out.isSome then .error "duplicate --out flag"
        else go rest { acc with out := some v }
    | "--only" :: v :: rest =>
        if acc.only.isSome then .error "duplicate --only flag"
        else go rest { acc with only := some v }
    | flag :: _ =>
        .error s!"unknown or incomplete flag: '{flag}'"
  go args {}

private structure BatchArgs where
  list   : Option String := none
  outDir : Option String := none

private def parseBatchArgs (args : List String) : Except String BatchArgs :=
  let rec go (rem : List String) (acc : BatchArgs) : Except String BatchArgs :=
    match rem with
    | [] => .ok acc
    | "--list" :: v :: rest =>
        if acc.list.isSome then .error "duplicate --list flag"
        else go rest { acc with list := some v }
    | "--out-dir" :: v :: rest =>
        if acc.outDir.isSome then .error "duplicate --out-dir flag"
        else go rest { acc with outDir := some v }
    | flag :: _ =>
        .error s!"unknown or incomplete flag: '{flag}'"
  go args {}

private def writeLogBytes (path : System.FilePath) (bytes : List UInt8) : IO Unit := do
  match path.parent with
  | some dir =>
      if dir.toString != "" then
        IO.FS.createDirAll dir
  | none => pure ()
  IO.FS.writeBinFile path (ByteArray.mk bytes.toArray)

private def runTraceCmd (args : List String) : IO UInt32 := do
  match parseTraceArgs args with
  | .error msg =>
      IO.eprintln s!"error: {msg}"
      return 2
  | .ok parsed =>
      match parsed.seed, parsed.config, parsed.out with
      | some seed, some cfgStr, some outPath =>
          let filter ← match parsed.only with
            | none => pure FaultFilter.all
            | some onlyStr =>
                match parseOnlyFilter onlyStr with
                | .ok f => pure f
                | .error msg =>
                    IO.eprintln s!"error: {msg}"
                    return 2
          match decodeBase64url cfgStr.trimAscii.toString with
          | .error cerr =>
              IO.eprintln s!"error: {formatConfigError cerr}"
              return 2
          | .ok cfg =>
              match runForConfig cfg seed filter with
              | .error msg =>
                  IO.eprintln s!"error: {msg}"
                  return 2
              | .ok out =>
                  writeLogBytes outPath out.logBytes
                  IO.println s!"{hex64 out.traceHash}\t{out.records.length}\t{endReasonStr out.endReason}\t{violationKindOf out}"
                  return 0
      | _, _, _ =>
          IO.eprintln "error: trace requires --seed U64 --config BASE64URL --out FILE [--only IDS]"
          return 2

private structure BatchEntry where
  key    : String
  seed   : UInt64
  cfg    : Config
  filter : FaultFilter

private def parseBatchLine (lineNo : Nat) (rawLine : String) : Except String (Option BatchEntry) :=
  let line := rawLine.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then
    .ok none
  else
    let cols := line.splitOn "\t"
    match cols with
    | [key, seedStr, cfgStr] =>
        if key.isEmpty then .error s!"line {lineNo}: empty key"
        else match parseU64Decimal seedStr.trimAscii.toString with
          | none => .error s!"line {lineNo}: invalid seed '{seedStr}'"
          | some seed =>
              match decodeBase64url cfgStr.trimAscii.toString with
              | .error cerr => .error s!"line {lineNo}: {formatConfigError cerr}"
              | .ok cfg => .ok (some { key, seed, cfg, filter := .all })
    | [key, seedStr, cfgStr, onlyStr] =>
        if key.isEmpty then .error s!"line {lineNo}: empty key"
        else match parseU64Decimal seedStr.trimAscii.toString with
          | none => .error s!"line {lineNo}: invalid seed '{seedStr}'"
          | some seed =>
              match decodeBase64url cfgStr.trimAscii.toString with
              | .error cerr => .error s!"line {lineNo}: {formatConfigError cerr}"
              | .ok cfg =>
                  let os := onlyStr.trimAscii.toString
                  let filtRes :=
                    if os.isEmpty || os == "-" then .ok FaultFilter.all
                    else parseOnlyFilter os
                  match filtRes with
                  | .error e => .error s!"line {lineNo}: {e}"
                  | .ok filter => .ok (some { key, seed, cfg, filter })
    | [seedStr, cfgStr] =>
        match parseU64Decimal seedStr.trimAscii.toString with
        | none => .error s!"line {lineNo}: invalid seed '{seedStr}'"
        | some seed =>
            match decodeBase64url cfgStr.trimAscii.toString with
            | .error cerr => .error s!"line {lineNo}: {formatConfigError cerr}"
            | .ok cfg => .ok (some { key := s!"run_{lineNo}", seed, cfg, filter := .all })
    | _ =>
        .error s!"line {lineNo}: expected 2, 3, or 4 tab-separated columns"

private def parseBatchLines (lines : List String) : Except String (List BatchEntry) :=
  let rec go (idx : Nat) (rem : List String) (acc : List BatchEntry) :
      Except String (List BatchEntry) :=
    match rem with
    | [] => .ok acc.reverse
    | l :: rest =>
        match parseBatchLine idx l with
        | .error e => .error e
        | .ok none => go (idx + 1) rest acc
        | .ok (some entry) => go (idx + 1) rest (entry :: acc)
  go 1 lines []

private def runBatchEntries (outDir : System.FilePath) (entries : List BatchEntry) : IO UInt32 := do
  let rec go (rem : List BatchEntry) : IO UInt32 := do
    match rem with
    | [] => return 0
    | entry :: rest =>
        match runForConfig entry.cfg entry.seed entry.filter with
        | .error msg =>
            IO.eprintln s!"error ({entry.key}): {msg}"
            return 2
        | .ok out =>
            let outPath : System.FilePath := outDir / s!"{entry.key}.log"
            writeLogBytes outPath out.logBytes
            IO.println s!"{entry.key}\t{hex64 out.traceHash}\t{out.records.length}\t{endReasonStr out.endReason}\t{violationKindOf out}"
            go rest
  go entries

private def runBatchCmd (args : List String) : IO UInt32 := do
  match parseBatchArgs args with
  | .error msg =>
      IO.eprintln s!"error: {msg}"
      return 2
  | .ok parsed =>
      match parsed.list, parsed.outDir with
      | some listPath, some outDirStr =>
          let content ← try
            let s ← IO.FS.readFile listPath
            pure (Except.ok s)
          catch e =>
            pure (Except.error s!"failed to read '{listPath}': {e}")
          match content with
          | .error msg =>
              IO.eprintln s!"error: {msg}"
              return 2
          | .ok text =>
              let lines := text.splitOn "\n"
              match parseBatchLines lines with
              | .error msg =>
                  IO.eprintln s!"error: {msg}"
                  return 2
              | .ok entries =>
                  let outDir : System.FilePath := outDirStr
                  IO.FS.createDirAll outDir
                  runBatchEntries outDir entries
      | _, _ =>
          IO.eprintln "error: batch requires --list FILE --out-dir DIR"
          return 2

private def usage : String :=
  "usage:\n" ++
  "  bloodline-spec trace --seed U64 --config BASE64URL --out FILE [--only IDS]\n" ++
  "  bloodline-spec batch --list FILE --out-dir DIR"

-- Parser unit guards checked at `lake build` time
#guard parseU64Decimal "0" == some 0
#guard parseU64Decimal "18446744073709551615" == some 18446744073709551615
#guard parseU64Decimal "18446744073709551616" == none
#guard parseU64Decimal "-1" == none
#guard parseU64Decimal "" == none
#guard parseU64 "0x10" == some 16
#guard parseOnlyFilter "" == .ok (.only [])
#guard parseOnlyFilter "1,0x2,3" == .ok (.only [1, 2, 3])
#guard (parseOnlyFilter "1,bad").isOk == false
#guard (parseTraceArgs ["--seed", "1", "--config", "abc", "--out", "x.log"]).isOk == true
#guard (parseTraceArgs ["--seed", "abc", "--config", "x", "--out", "y"]).isOk == false
#guard (parseBatchArgs ["--list", "a.tsv", "--out-dir", "out"]).isOk == true
#guard (parseBatchArgs ["--unknown"]).isOk == false

end Bloodline.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | "trace" :: rest => Bloodline.Cli.runTraceCmd rest
  | "batch" :: rest => Bloodline.Cli.runBatchCmd rest
  | _ =>
      IO.eprintln Bloodline.Cli.usage
      return 2
