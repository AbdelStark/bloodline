import Bloodline.Bits
import Bloodline.Engine

namespace Bloodline.Echo

open Bloodline.Bits
open Bloodline.Engine

/-- Per-node state for the Echo conformance workload (RFC-0012#echo-workload). -/
structure EchoState where
  count  : UInt64 := 0
  endOff : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

/-- Echo handler exercising raw writes, fsyncs, holes, multi-sector writes, timers, clocks, and RNG. -/
def handle (ctx : ProtocolCtx) (s : EchoState) (ev : ProtoEvent) :
    EchoState × Random.NodeRng × List Op :=
  match ev with
  | .boot =>
      let file0Size := ctx.files[0]!.size.toUInt64
      let (d, rng1) := ctx.rng.below 10000
      ({ count := 0, endOff := file0Size }, rng1, [.setTimer 0 (10000 + d)])

  | .request id arg =>
      let recBytes := encodeU64LE id.toUInt64 ++ encodeU64LE arg ++ encodeU64LE ctx.monoUs
      let writeOp := Op.write 0 s.endOff.toNat recBytes
      let fsyncOps := if id % 2 == 0 then [Op.fsync 0] else []
      let msgPayload := encodeU32LE id ++ encodeU64LE ctx.wallUs
      let sendOps := (List.range ctx.nodes.toNat).filterMap (fun idx =>
        let peer := idx.toUInt8
        if peer == ctx.node then none else some (Op.send peer msgPayload))
      ({ s with endOff := s.endOff + 24 }, ctx.rng, [writeOp] ++ fsyncOps ++ sendOps)

  | .message _from payload =>
      let nextCount := s.count + 1
      let slice := (payload.drop 4).take 8
      let off := ((nextCount % 128) * 8).toNat
      let writeOp := Op.write 1 off slice
      let fsyncOps := if nextCount % 4 == 0 then [Op.fsync 1] else []
      let timerOps :=
        if nextCount % 16 == 0 then [Op.cancelTimer 0]
        else if nextCount % 16 == 8 then [Op.setTimer 0 5000]
        else []
      ({ s with count := nextCount }, ctx.rng, [writeOp] ++ fsyncOps ++ timerOps)

  | .timer tid =>
      if tid != 0 then
        (s, ctx.rng, [])
      else
        let (r, rng1) := ctx.rng.next
        let (o, rng2) := rng1.below 4096
        let fillByte : UInt8 := (r &&& 255).toUInt8
        let writeOp := Op.write 2 o.toNat (List.replicate 700 fillByte)
        let fsyncOps := if (r &&& 256) != 0 then [Op.fsync 2] else []
        let (d, rng3) := rng2.below 10000
        let timerOp := Op.setTimer 0 (10000 + d)
        (s, rng3, [writeOp] ++ fsyncOps ++ [timerOp])

/-- Bundled `ProtocolImpl` for the Echo conformance workload. -/
def protocol : ProtocolImpl EchoState :=
  { initState := {}
    handle := handle
    onCrash := fun _ => {} }

-- Smoke check: Echo runs deterministically under default chaos profile
#guard
  let cfg : Config.Config := { Config.profile .default .echo with maxEvents := 200 }
  let out1 := Engine.run protocol Engine.noopMonitor cfg 42 .all
  let out2 := Engine.run protocol Engine.noopMonitor cfg 42 .all
  out1.traceHash == out2.traceHash && out1.steps == 200 && out1.endReason == .budget

end Bloodline.Echo
