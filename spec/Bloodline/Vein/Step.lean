import Bloodline.Bits
import Bloodline.Wal
import Bloodline.Engine
import Bloodline.Monitor

namespace Bloodline.Vein

open Bloodline.Bits
open Bloodline.Engine
open Bloodline.Monitor

/-- Planted bug mode for VeinState (RFC-0010#bug-mode). -/
inductive VeinBug where
  | none
  | issueBeforeSync
  deriving Repr, DecidableEq, Inhabited

def VeinBug.fromUInt8 : UInt8 → VeinBug
  | 1 => .issueBeforeSync
  | _ => .none

/-- Storage files for Vein: file 0 = state, file 1 = anchor (RFC-0010#storage). -/
def stateFile : FileId := 0
def anchorFile : FileId := 1

/-- Default stateful capacity before retiring to stateless mode. -/
def defaultCapacity : UInt64 := 64

/-- WAL record payloads stored in state (file 0) and anchor (file 1). -/
inductive VeinRecord where
  | highWater (hw : UInt64)
  | retired
  deriving Repr, DecidableEq

/-- Encode a `VeinRecord` to little-endian bytes. -/
def encodeRecord : VeinRecord → List UInt8
  | .highWater hw => 1 :: encodeU64LE hw
  | .retired      => [2]

/-- Decode a `VeinRecord` from little-endian bytes. -/
def decodeRecord : List UInt8 → Option VeinRecord
  | 1 :: rest =>
      if rest.length != 8 then none
      else (decodeU64LE rest).map .highWater
  | [2] => some .retired
  | _ => none

/-- Summary of a single Vein WAL file after scanning. -/
inductive FileSummary where
  | empty
  | highWater (hw : UInt64)
  | retired
  deriving Repr, DecidableEq

/-- Summarize a decoded list of WAL records from one copy. -/
def summarize (recs : List VeinRecord) : FileSummary :=
  recs.foldl
    (fun acc r =>
      match acc, r with
      | .retired, _ => .retired
      | _, .retired => .retired
      | _, .highWater hw => .highWater hw)
    .empty

/-- Operational mode of a Vein signer (RFC-0010#theorem). -/
inductive Mode where
  | stateful (next : Nat)
  | stateless
  deriving Repr, DecidableEq, Inhabited

/-- Pure recovery rule over two high-water marks (RFC-0010#theorem). -/
def recover : Option Nat → Option Nat → Mode
  | some s, some a => if s = a ∨ s = a + 1 then .stateful s else .stateless
  | _, _ => .stateless

/-- Full 7-row recovery classification (RFC-0010#recovery). -/
inductive RecoveryAction where
  | provision
  | enterStateful (next : UInt64)
  | enterStateless
  | retireAndStateless
  deriving Repr, DecidableEq

/-- Classify recovery from `(stateSummary, anchorSummary)` per the RFC-0010 7-row table. -/
def classifyRecovery : FileSummary → FileSummary → RecoveryAction
  | .empty, .empty => .provision
  | .retired, _    => .enterStateless
  | _, .retired    => .enterStateless
  | .highWater s, .highWater a =>
      if s == a || s == a + 1 then .enterStateful s else .retireAndStateless
  | _, _ => .retireAndStateless

/-- Per-node Vein runtime state. -/
structure VeinState where
  mode : Mode := .stateless
  deriving Repr, DecidableEq, Inhabited

/-- Recovery/provisioning handler executed on `Boot`. -/
def handleBoot (stateRecs anchorRecs : List VeinRecord) : VeinState × List Op :=
  let sSum := summarize stateRecs
  let aSum := summarize anchorRecs
  match classifyRecovery sSum aSum with
  | .provision =>
      let hw0 := [encodeRecord (.highWater 0)]
      ({ mode := .stateful 0 }, [Op.commit stateFile hw0, Op.commit anchorFile hw0])
  | .enterStateful next =>
      ({ mode := .stateful next.toNat }, [])
  | .enterStateless =>
      ({ mode := .stateless }, [])
  | .retireAndStateless =>
      let ret := [encodeRecord .retired]
      ({ mode := .stateless }, [Op.commit stateFile ret, Op.commit anchorFile ret])

/-- Issue handler executed on `Request` (RFC-0010#issue and #bug-mode). -/
def handleRequest (bug : VeinBug) (capacity : UInt64) (s : VeinState) (reqId : UInt32) :
    VeinState × List Op :=
  match s.mode with
  | .stateless =>
      (s, [Op.observe (obsStatelessSigned reqId)])
  | .stateful n =>
      if n.toUInt64 ≥ capacity then
        let ret := [encodeRecord .retired]
        ({ mode := .stateless }, [
          Op.commit stateFile ret,
          Op.commit anchorFile ret,
          Op.observe (obsStatelessSigned reqId)
        ])
      else
        let nextHw : UInt64 := (n + 1).toUInt64
        let recBytes := [encodeRecord (.highWater nextHw)]
        let persistOps :=
          match bug with
          | .none => [Op.commit stateFile recBytes, Op.commit anchorFile recBytes]
          | .issueBeforeSync => [Op.stage stateFile recBytes, Op.stage anchorFile recBytes]
        ({ mode := .stateful (n + 1) }, persistOps ++ [Op.observe (obsIndexIssued reqId n.toUInt64)])

/-- Adapter connecting Vein to `Engine.ProtocolImpl` for the trace emitter. -/
def protocol (bug : VeinBug := .none) (capacity : UInt64 := defaultCapacity) :
    ProtocolImpl VeinState :=
  { initState := {}
    handle := fun ctx s ev =>
      match ev with
      | .boot =>
          let (rec0, ops0) := Wal.prepareOpen stateFile ctx.files[stateFile.toNat]!.volatile
          let (rec1, ops1) := Wal.prepareOpen anchorFile ctx.files[anchorFile.toNat]!.volatile
          let toDiskOp : Wal.WalOp → Op
            | .write f off bytes => Op.write f off bytes
            | .fsync f => Op.fsync f
          let sRecs := rec0.records.filterMap decodeRecord
          let aRecs := rec1.records.filterMap decodeRecord
          let (s', bootOps) := handleBoot sRecs aRecs
          (s', ctx.rng, ops0.map toDiskOp ++ ops1.map toDiskOp ++ bootOps)
      | .request id _ =>
          let (s', ops) := handleRequest bug capacity s id
          (s', ctx.rng, ops)
      | .message _ _ => (s, ctx.rng, [])
      | .timer _ => (s, ctx.rng, [])
    onCrash := fun _ => { mode := .stateless } }

-- Codec round-trip guards
#guard decodeRecord (encodeRecord (.highWater 42)) == some (.highWater 42)
#guard decodeRecord (encodeRecord .retired) == some .retired

-- Guards for all 7 rows of the RFC-0010 recovery table:
-- Row 1: no records, no records -> provision, Stateful(0)
#guard classifyRecovery .empty .empty == .provision
-- Row 2: Retired in either -> Stateless
#guard classifyRecovery .retired (.highWater 3) == .enterStateless
#guard classifyRecovery (.highWater 3) .retired == .enterStateless
-- Row 3: s == a -> Stateful(s)
#guard classifyRecovery (.highWater 5) (.highWater 5) == .enterStateful 5
-- Row 4: s == a + 1 -> Stateful(s) (crash between steps 2 and 3, or anchor rolled back by 1)
#guard classifyRecovery (.highWater 6) (.highWater 5) == .enterStateful 6
-- Row 5: s < a -> retire, Stateless (state rolled back)
#guard classifyRecovery (.highWater 4) (.highWater 5) == .retireAndStateless
-- Row 6: s > a + 1 -> retire, Stateless (anchor rolled back by >1)
#guard classifyRecovery (.highWater 7) (.highWater 5) == .retireAndStateless
-- Row 7: one missing -> retire, Stateless
#guard classifyRecovery (.highWater 0) .empty == .retireAndStateless
#guard classifyRecovery .empty (.highWater 0) == .retireAndStateless

-- 3-node Vein run with rollback enabled passes with 0 IndexReused violations
#guard
  let cfg : Config.Config := { Config.profile .default .vein with
    nodes := 3, rollbackPpm := 200000, maxEvents := 300 }
  let out := Engine.run (protocol .none) (Monitor.hook .vein) cfg 1 .all
  out.endReason == .budget

end Bloodline.Vein
