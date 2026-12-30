import Bloodline.Bits
import Bloodline.Config

namespace Bloodline.Log

open Bloodline.Bits
open Bloodline.Config

/-- Sentinel value for an unused `node` or `peer` field (RFC-0006). -/
def noNode : UInt8 := 255

/-- 4-byte log header magic `"BLDL"`. -/
def magicBytes : List UInt8 := [0x42, 0x4C, 0x44, 0x4C]

/-- Log format version 1. -/
def logVersion : UInt16 := 1

/-- Header flag bit 0: a fault filter was active. -/
def flagFilterActive : UInt16 := 1

/-- Reason a run terminated, stored in `End.tag` (RFC-0006). -/
inductive EndReason where
  | budget
  | violation
  | quiescent
  deriving Repr, DecidableEq

def EndReason.toUInt8 : EndReason → UInt8
  | .budget    => 0
  | .violation => 1
  | .quiescent => 2

/-- All 16 event-log record kinds (RFC-0006#record-32-bytes). -/
inductive RecordKind where
  | epoch
  | boot
  | crash
  | send
  | blocked
  | deliver
  | discard
  | timer
  | request
  | write
  | fsync
  | fault
  | observe
  | violation
  | diskImage
  | endRec
  deriving Repr, DecidableEq

def RecordKind.toUInt8 : RecordKind → UInt8
  | .epoch     => 1
  | .boot      => 2
  | .crash     => 3
  | .send      => 4
  | .blocked   => 5
  | .deliver   => 6
  | .discard   => 7
  | .timer     => 8
  | .request   => 9
  | .write     => 10
  | .fsync     => 11
  | .fault     => 12
  | .observe   => 13
  | .violation => 14
  | .diskImage => 15
  | .endRec    => 16

def RecordKind.fromUInt8 : UInt8 → Option RecordKind
  | 1  => some .epoch
  | 2  => some .boot
  | 3  => some .crash
  | 4  => some .send
  | 5  => some .blocked
  | 6  => some .deliver
  | 7  => some .discard
  | 8  => some .timer
  | 9  => some .request
  | 10 => some .write
  | 11 => some .fsync
  | 12 => some .fault
  | 13 => some .observe
  | 14 => some .violation
  | 15 => some .diskImage
  | 16 => some .endRec
  | _  => none

def RecordKind.name : RecordKind → String
  | .epoch     => "Epoch"
  | .boot      => "Boot"
  | .crash     => "Crash"
  | .send      => "Send"
  | .blocked   => "Blocked"
  | .deliver   => "Deliver"
  | .discard   => "Discard"
  | .timer     => "Timer"
  | .request   => "Request"
  | .write     => "Write"
  | .fsync     => "Fsync"
  | .fault     => "Fault"
  | .observe   => "Observe"
  | .violation => "Violation"
  | .diskImage => "DiskImage"
  | .endRec    => "End"

/-- 96-byte log header (RFC-0006#log-header-96-bytes). -/
structure Header where
  version : UInt16 := logVersion
  flags   : UInt16 := 0
  seed    : UInt64
  config  : Config
  deriving Repr, DecidableEq

/-- 32-byte event-log record (RFC-0006#record-32-bytes). -/
structure Record where
  timeUs : UInt64
  kind   : RecordKind
  node   : UInt8
  peer   : UInt8
  tag    : UInt8
  aux    : UInt32
  a      : UInt64
  b      : UInt64
  deriving Repr, DecidableEq

/-- Complete decoded event log. -/
structure EventLog where
  header  : Header
  records : List Record
  deriving Repr, DecidableEq

/-- Typed log decoding errors (RFC-0006#failure-modes). -/
inductive LogError where
  | length (got : Nat)
  | badMagic
  | badVersion (got : UInt16)
  | badFlags (got : UInt16)
  | badConfig (err : ConfigError)
  | unknownKind (index : Nat) (got : UInt8)
  | missingEnd
  deriving Repr, DecidableEq

-- Constructors for all 16 record kinds setting unused fields per RFC-0006

def mkEpoch (timeUs epoch blocked : UInt64) : Record :=
  { timeUs, kind := .epoch, node := noNode, peer := noNode, tag := 0, aux := 0, a := epoch, b := blocked }

def mkBoot (timeUs : UInt64) (node : UInt8) (incarnation : UInt32) : Record :=
  { timeUs, kind := .boot, node, peer := noNode, tag := 0, aux := incarnation, a := 0, b := 0 }

def mkCrash (timeUs : UInt64) (node : UInt8) (atOp : Bool) (incarnation : UInt32) : Record :=
  { timeUs, kind := .crash, node, peer := noNode, tag := if atOp then 1 else 0, aux := incarnation, a := 0, b := 0 }

def mkSend (timeUs : UInt64) (src dst : UInt8) (length : UInt32) (msg digest : UInt64) : Record :=
  { timeUs, kind := .send, node := src, peer := dst, tag := 0, aux := length, a := msg, b := digest }

def mkBlocked (timeUs : UInt64) (src dst : UInt8) (msg : UInt64) : Record :=
  { timeUs, kind := .blocked, node := src, peer := dst, tag := 0, aux := 0, a := msg, b := 0 }

def mkDeliver (timeUs : UInt64) (dst src : UInt8) (length : UInt32) (msg digest : UInt64) : Record :=
  { timeUs, kind := .deliver, node := dst, peer := src, tag := 0, aux := length, a := msg, b := digest }

def mkDiscard (timeUs : UInt64) (dst src : UInt8) (msg : UInt64) : Record :=
  { timeUs, kind := .discard, node := dst, peer := src, tag := 0, aux := 0, a := msg, b := 0 }

def mkTimer (timeUs : UInt64) (node timerId : UInt8) : Record :=
  { timeUs, kind := .timer, node, peer := noNode, tag := timerId, aux := 0, a := 0, b := 0 }

def mkRequest (timeUs : UInt64) (node : UInt8) (reqId arg : UInt64) : Record :=
  { timeUs, kind := .request, node, peer := noNode, tag := 0, aux := 0, a := reqId, b := arg }

def mkWrite (timeUs : UInt64) (node file : UInt8) (length : UInt32) (offset digest : UInt64) : Record :=
  { timeUs, kind := .write, node, peer := noNode, tag := file, aux := length, a := offset, b := digest }

def mkFsync (timeUs : UInt64) (node file : UInt8) (fileSize : UInt64) : Record :=
  { timeUs, kind := .fsync, node, peer := noNode, tag := file, aux := 0, a := fileSize, b := 0 }

def mkFault (timeUs : UInt64) (node peer faultKind : UInt8) (id param : UInt64) : Record :=
  { timeUs, kind := .fault, node, peer, tag := faultKind, aux := 0, a := id, b := param }

def mkObserve (timeUs : UInt64) (node obsTag : UInt8) (aux : UInt32) (a b : UInt64) : Record :=
  { timeUs, kind := .observe, node, peer := noNode, tag := obsTag, aux, a, b }

def mkViolation (timeUs : UInt64) (node violKind : UInt8) (aux : UInt32) (a b : UInt64) : Record :=
  { timeUs, kind := .violation, node, peer := noNode, tag := violKind, aux, a, b }

def mkDiskImage (timeUs : UInt64) (node file : UInt8) (durableSize durableDigest : UInt64) : Record :=
  { timeUs, kind := .diskImage, node, peer := noNode, tag := file, aux := 0, a := durableSize, b := durableDigest }

def mkEnd (timeUs : UInt64) (reason : EndReason) (steps recordsBeforeEnd : UInt64) : Record :=
  { timeUs, kind := .endRec, node := noNode, peer := noNode, tag := reason.toUInt8, aux := 0, a := steps, b := recordsBeforeEnd }

/-- Encode a 96-byte log header. -/
def encodeHeader (h : Header) : List UInt8 :=
  magicBytes
    ++ encodeU16LE h.version
    ++ encodeU16LE h.flags
    ++ encodeU64LE h.seed
    ++ Config.encode h.config

/-- Encode a 32-byte event-log record. -/
def encodeRecord (r : Record) : List UInt8 :=
  encodeU64LE r.timeUs
    ++ [r.kind.toUInt8, r.node, r.peer, r.tag]
    ++ encodeU32LE r.aux
    ++ encodeU64LE r.a
    ++ encodeU64LE r.b

/-- Encode a full event log (header + records). -/
def encodeLog (log : EventLog) : List UInt8 :=
  encodeHeader log.header ++ log.records.flatMap encodeRecord

/-- Decode a 96-byte log header. -/
def decodeHeader (bs : List UInt8) : Except LogError Header := do
  if bs.length != 96 then
    throw (.length bs.length)
  if bs.take 4 != magicBytes then
    throw .badMagic
  let version := (decodeU16LE ((bs.drop 4).take 2)).getD 0
  if version != logVersion then
    throw (.badVersion version)
  let flags := (decodeU16LE ((bs.drop 6).take 2)).getD 0
  if (flags &&& 0xFFFE) != 0 then
    throw (.badFlags flags)
  let seed := (decodeU64LE ((bs.drop 8).take 8)).getD 0
  let cfg ← match Config.decode (bs.drop 16) with
    | .ok c => pure c
    | .error e => throw (.badConfig e)
  pure { version, flags, seed, config := cfg }

/-- Decode one 32-byte record at event index `index`. -/
def decodeRecord (index : Nat) (bs : List UInt8) : Except LogError Record := do
  if bs.length != 32 then
    throw (.length bs.length)
  let timeUs := (decodeU64LE (bs.take 8)).getD 0
  let kindByte := bs.getD 8 0
  let kind ← match RecordKind.fromUInt8 kindByte with
    | some k => pure k
    | none => throw (.unknownKind index kindByte)
  let node := bs.getD 9 0
  let peer := bs.getD 10 0
  let tag  := bs.getD 11 0
  let aux  := (decodeU32LE ((bs.drop 12).take 4)).getD 0
  let a    := (decodeU64LE ((bs.drop 16).take 8)).getD 0
  let b    := (decodeU64LE ((bs.drop 24).take 8)).getD 0
  pure { timeUs, kind, node, peer, tag, aux, a, b }

private def decodeRecordsAux (index : Nat) (bs : List UInt8) (acc : List Record) :
    Except LogError (List Record) :=
  match bs with
  | [] => .ok acc.reverse
  | b :: rest =>
      let all := b :: rest
      if _h : all.length < 32 then
        .error (.length all.length)
      else
        match decodeRecord index (all.take 32) with
        | .error e => .error e
        | .ok r => decodeRecordsAux (index + 1) (all.drop 32) (r :: acc)
termination_by bs.length
decreasing_by
  simp_wf
  simp only [all, List.length_cons] at _h ⊢
  omega

/-- Decode a complete event log, checking framing, kinds, and trailing `End` record. -/
def decodeLog (bs : List UInt8) : Except LogError EventLog := do
  if bs.length < 96 || (bs.length - 96) % 32 != 0 then
    throw (.length bs.length)
  let header ← decodeHeader (bs.take 96)
  let records ← decodeRecordsAux 0 (bs.drop 96) []
  match records.getLast? with
  | some last =>
      if last.kind != .endRec then
        throw .missingEnd
      pure { header, records }
  | none => throw .missingEnd

/-- 64-bit FNV-1a trace hash over the complete encoded log (header + records). -/
def traceHash (logBytes : List UInt8) : UInt64 :=
  fnv1a logBytes

/-- Trace hash formatted as 16 lowercase hexadecimal digits. -/
def traceHashHex (logBytes : List UInt8) : String :=
  hex64 (traceHash logBytes)

/-- Format a decoded record as one TSV row: `index\ttime_us\tkind\tnode\tpeer\ttag\taux\ta\tb`. -/
def formatRecordRow (idx : Nat) (r : Record) : String :=
  s!"{idx}\t{r.timeUs}\t{r.kind.name}\t{r.node}\t{r.peer}\t{r.tag}\t{r.aux}\t{r.a}\t{r.b}"

/-- Canonical fixture log containing all 16 record kinds (RFC-0006#testing-strategy). -/
def fixtureAllKinds : EventLog :=
  let header : Header := {
    version := logVersion
    flags   := 0
    seed    := 42
    config  := Config.profile .default .raft
  }
  let records : List Record := [
    mkEpoch     0     0 0,
    mkBoot      0     0 0,
    mkCrash     100   1 true 0,
    mkSend      200   0 1 64 1 0x1111222233334444,
    mkBlocked   250   0 2 2,
    mkDeliver   300   1 0 64 1 0x1111222233334444,
    mkDiscard   350   2 0 3,
    mkTimer     400   0 0,
    mkRequest   500   0 1 9999,
    mkWrite     600   0 0 512 0 0x5555666677778888,
    mkFsync     700   0 0 512,
    mkFault     800   0 1 1 72057594037927936 0,
    mkObserve   900   0 1 1 0 0,
    mkViolation 1000  1 1 1 0 1,
    mkDiskImage 1000  0 0 512 0x9999aaaabbbbcccc,
    mkEnd       1000  .violation 10 15
  ]
  { header, records }

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

#guard (encodeHeader fixtureAllKinds.header).length == 96
#guard fixtureAllKinds.records.all (fun r => (encodeRecord r).length == 32)
#guard (encodeLog fixtureAllKinds).length == 96 + 16 * 32
#guard decodeLog (encodeLog fixtureAllKinds) == .ok fixtureAllKinds
#guard (traceHashHex (encodeLog fixtureAllKinds)).length == 16
#guard traceHashHex (encodeLog fixtureAllKinds) == "7b06c387cc2b4402"
#guard decodeLog ((encodeLog fixtureAllKinds).dropLast) == .error (.length (96 + 16 * 32 - 1))

end Bloodline.Log
