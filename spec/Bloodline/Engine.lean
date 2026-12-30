import Bloodline.Bits
import Bloodline.Random
import Bloodline.Config
import Bloodline.Log
import Bloodline.Disk
import Bloodline.Wal

namespace Bloodline.Engine

open Bloodline.Bits
open Bloodline.Random
open Bloodline.Config
open Bloodline.Log
open Bloodline.Disk

abbrev NodeId := UInt8
abbrev FileId := UInt8
abbrev TimerId := UInt8

/-- Observation emitted by a protocol for online monitors (RFC-0007). -/
structure Observation where
  tag : UInt8
  aux : UInt32
  a   : UInt64
  b   : UInt64
  deriving Repr, DecidableEq

/-- Pure effect operations returned by a Lean protocol handler (RFC-0011). -/
inductive Op where
  | write (file : FileId) (offset : Nat) (bytes : List UInt8)
  | fsync (file : FileId)
  | commit (file : FileId) (records : List (List UInt8))
  | stage (file : FileId) (records : List (List UInt8))
  | send (to : NodeId) (payload : List UInt8)
  | setTimer (timer : TimerId) (delayUs : UInt64)
  | cancelTimer (timer : TimerId)
  | observe (o : Observation)
  deriving Repr, DecidableEq

/-- Inputs delivered to a protocol handler. -/
inductive ProtoEvent where
  | boot
  | message (fromNode : NodeId) (payload : List UInt8)
  | timer (timer : TimerId)
  | request (id : UInt32) (arg : UInt64)
  deriving Repr, DecidableEq

/-- Read-only node context passed into a pure protocol handler. -/
structure ProtocolCtx where
  node   : NodeId
  nodes  : UInt8
  monoUs : UInt64
  wallUs : UInt64
  files  : Array Disk.File
  rng    : NodeRng

/-- Protocol handler interface generic in per-node state `S`. -/
structure ProtocolImpl (S : Type) where
  initState : S
  handle    : ProtocolCtx → S → ProtoEvent → S × NodeRng × List Op
  onCrash   : S → S := fun _ => initState

/-- Pluggable online monitor hook (implemented in `Bloodline.Monitor`). -/
structure MonitorHook (M : Type) where
  init     : M
  onRecord : M → Log.Record → M × Option Log.Record

/-- Default no-op monitor for protocol-only runs. -/
def noopMonitor : MonitorHook Unit :=
  { init := (), onRecord := fun _ _ => ((), none) }

/-- Scheduler events ordered by unique `(time, seq)` (RFC-0003). -/
inductive Event where
  | epoch (e : UInt64)
  | boot (node : UInt8)
  | request (id : UInt32)
  | deliver (to fromNode : UInt8) (msg : UInt64) (payload : List UInt8)
  | timer (node timer : UInt8) (gen : UInt32)
  | armCrash (node : UInt8) (fault : UInt64) (countdown : UInt32)
  | jump (node : UInt8) (fault : UInt64) (amount : Int)
  deriving Repr, DecidableEq

/-- Priority-queue entry with unique `(time, seq)` tie-breaker. -/
structure Entry where
  time  : UInt64
  seq   : UInt64
  event : Event
  deriving Repr, DecidableEq

private def entryLt (a b : Entry) : Bool :=
  a.time < b.time || (a.time == b.time && a.seq < b.seq)

/-- Total binary min-heap over `Array Entry`. -/
structure EventQueue where
  heap : Array Entry := #[]
  deriving Repr

private def siftUp (arr : Array Entry) (idx : Nat) : Array Entry :=
  if _h : idx == 0 then
    arr
  else
    let parent := (idx - 1) / 2
    match arr[idx]?, arr[parent]? with
    | some cur, some par =>
        if entryLt cur par then
          let arr' := (arr.set! idx par).set! parent cur
          siftUp arr' parent
        else
          arr
    | _, _ => arr
termination_by idx
decreasing_by
  simp_wf
  have : idx ≠ 0 := by
    intro heq; simp [heq] at _h
  omega

private def siftDown (arr : Array Entry) (idx : Nat) : Nat → Array Entry
  | 0 => arr
  | fuel + 1 =>
      let n := arr.size
      let left := 2 * idx + 1
      if left ≥ n then
        arr
      else
        let right := left + 1
        let smallest :=
          match arr[idx]?, arr[left]? with
          | some cur, some l => if entryLt l cur then left else idx
          | _, _ => idx
        let smallest :=
          if right < n then
            match arr[smallest]?, arr[right]? with
            | some s, some r => if entryLt r s then right else smallest
            | _, _ => smallest
          else
            smallest
        if smallest == idx then
          arr
        else
          match arr[idx]?, arr[smallest]? with
          | some cur, some sm =>
              let arr' := (arr.set! idx sm).set! smallest cur
              siftDown arr' smallest fuel
          | _, _ => arr

def EventQueue.push (q : EventQueue) (e : Entry) : EventQueue :=
  let arr := q.heap.push e
  { heap := siftUp arr (arr.size - 1) }

def EventQueue.pop? (q : EventQueue) : Option (Entry × EventQueue) :=
  match q.heap[0]? with
  | none => none
  | some top =>
      if q.heap.size ≤ 1 then
        some (top, { heap := #[] })
      else
        match q.heap[q.heap.size - 1]? with
        | none => some (top, { heap := #[] })
        | some last =>
            let popped := (q.heap.pop).set! 0 last
            some (top, { heap := siftDown popped 0 popped.size })

/-- Armed crash trigger on a node (RFC-0003). -/
structure Armed where
  fault            : UInt64
  countdown        : UInt32
  initialCountdown : UInt32
  deriving Repr, DecidableEq

/-- Per-node simulator state. -/
structure NodeCore (S : Type) where
  up          : Bool := false
  dead        : Bool := false
  incarnation : UInt32 := 0
  bootTime    : UInt64 := 0
  armed       : Option Armed := none
  driftPpm    : Int := 0
  wallOffset  : Int := 0
  timerGen    : Array UInt32 := Array.replicate 8 0
  linkSeq     : Array UInt64 := Array.replicate 8 0
  fragmentSeq : UInt64 := 0
  rng         : NodeRng := { state := 0 }
  files       : Array Disk.File := Array.replicate 4 {}
  wals        : Array (Option Wal.Wal) := Array.replicate 4 none
  protoState  : S

instance [Inhabited S] : Inhabited (NodeCore S) where
  default := { protoState := default }

instance : Inhabited Disk.File where
  default := {}

/-- Full simulator world state. -/
structure World (S M : Type) where
  cfg       : Config
  seed      : UInt64
  filter    : FaultFilter
  now       : UInt64 := 0
  nextSeq   : UInt64 := 0
  steps     : UInt64 := 0
  nextMsg   : UInt64 := 0
  blocked   : UInt64 := 0
  queue     : EventQueue := {}
  nodes     : Array (NodeCore S)
  records   : Array Log.Record := #[]
  monitor   : M
  violated  : Bool := false

/-- Output of a completed simulation run. -/
structure RunOutput where
  header    : Log.Header
  records   : List Log.Record
  endReason : Log.EndReason
  steps     : UInt64
  virtualUs : UInt64
  logBytes  : List UInt8
  traceHash : UInt64
  deriving Repr

/-- Virtual-time budget cap: `2^40` microseconds (RFC-0003#configuration-bounds). -/
def maxVirtualUs : UInt64 := (1 : UInt64) <<< 40

/-- Encode a signed integer as 64-bit two's complement (RFC-0006 `Fault` parameter). -/
def intToU64 (x : Int) : UInt64 :=
  if x ≥ 0 then x.toNat.toUInt64 else (0 : UInt64) - (-x).toNat.toUInt64

/-- Node-local elapsed time with integer drift `d` ppm (RFC-0003#clocks). -/
def localTime (t : UInt64) (d : Int) : UInt64 :=
  if d ≥ 0 then
    (t.toNat + (t.toNat * d.toNat) / 1000000).toUInt64
  else
    (t.toNat - (t.toNat * (-d).toNat) / 1000000).toUInt64

/-- Node-local monotonic clock since boot (RFC-0003#clocks). -/
def nodeMonoUs (now bootTime : UInt64) (d : Int) : UInt64 :=
  localTime (now - bootTime) d

/-- Node-local wall clock in Unix microseconds (RFC-0003#clocks). -/
def nodeWallUs (now : UInt64) (d wallOffset : Int) : UInt64 :=
  let v : Int := 1700000000000000 + (localTime now d).toNat + wallOffset
  (Int.toNat (max 0 v)).toUInt64

/-- Convert a node-local timer delay into global real-time delay: `max(1, ceil(delay * 1e6 / (1e6 + d)))`. -/
def timerRealDelay (delay : UInt64) (d : Int) : UInt64 :=
  let denom : Nat := Int.toNat (1000000 + d)
  if denom == 0 then 1
  else
    let num : Nat := delay.toNat * 1000000
    let q : Nat := (num + denom - 1) / denom
    (max 1 q).toUInt64

private def pushEvent {S M : Type} (w : World S M) (time : UInt64) (ev : Event) : World S M :=
  let seq := w.nextSeq
  { w with
    nextSeq := seq + 1
    queue := w.queue.push { time, seq, event := ev } }

private def appendRecord {S M : Type} (mon : MonitorHook M) (w : World S M) (r : Log.Record) :
    World S M :=
  let w1 := { w with records := w.records.push r }
  if w1.violated then
    w1
  else
    let (m', viol?) := mon.onRecord w1.monitor r
    match viol? with
    | none => { w1 with monitor := m' }
    | some vr =>
        { w1 with
          monitor := m'
          records := w1.records.push vr
          violated := true }

private def modifyNode {S M : Type} [Inhabited S] (w : World S M) (node : NodeId)
    (f : NodeCore S → NodeCore S) : World S M :=
  let idx := node.toNat
  if idx < w.nodes.size then
    { w with nodes := w.nodes.set! idx (f w.nodes[idx]!) }
  else
    w

/-- Crash point hook before `Net.send`, `Disk.write`, and `Disk.fsync` (RFC-0003). -/
private def checkCrashPoint {S M : Type} [Inhabited S] (w : World S M) (node : NodeId) : World S M × Bool :=
  let n := w.nodes[node.toNat]!
  if n.dead then
    (w, true)
  else
    match n.armed with
    | none => (w, false)
    | some a =>
        let rem := a.countdown - 1
        if rem == 0 then
          let w' := modifyNode w node (fun nc =>
            { nc with dead := true, armed := some { a with countdown := 0 } })
          (w', true)
        else
          let w' := modifyNode w node (fun nc =>
            { nc with armed := some { a with countdown := rem } })
          (w', false)

private def execWrite {S M : Type} [Inhabited S] (mon : MonitorHook M) (w : World S M)
    (node : NodeId) (file : FileId) (offset : Nat) (bytes : List UInt8) : World S M × Bool :=
  let (w1, crashed) := checkCrashPoint w node
  if crashed then
    (w1, true)
  else
    let n := w1.nodes[node.toNat]!
    let fIdx := file.toNat
    let f := n.files[fIdx]!
    let (f', nextOrd) := f.write n.fragmentSeq offset bytes
    let w2 := modifyNode w1 node (fun nc =>
      { nc with files := nc.files.set! fIdx f', fragmentSeq := nextOrd })
    let r := mkWrite w2.now node file bytes.length.toUInt32 offset.toUInt64 (fnv1a bytes)
    (appendRecord mon w2 r, false)

private def execFsync {S M : Type} [Inhabited S] (mon : MonitorHook M) (w : World S M)
    (node : NodeId) (file : FileId) : World S M × Bool :=
  let (w1, crashed) := checkCrashPoint w node
  if crashed then
    (w1, true)
  else
    let n := w1.nodes[node.toNat]!
    let fIdx := file.toNat
    let f := n.files[fIdx]!
    let recordHist := w1.cfg.rollbackPpm > 0 && file == 0
    let f' := f.fsync recordHist
    let w2 := modifyNode w1 node (fun nc =>
      { nc with files := nc.files.set! fIdx f' })
    let r := mkFsync w2.now node file f'.size.toUInt64
    (appendRecord mon w2 r, false)

private def isBlocked (blocked : UInt64) (src dst : NodeId) : Bool :=
  let bit : UInt64 := (src.toNat * 8 + dst.toNat).toUInt64
  ((blocked >>> bit) &&& 1) != 0

private def execSend {S M : Type} [Inhabited S] (mon : MonitorHook M) (w : World S M)
    (src dst : NodeId) (payload : List UInt8) : World S M × Bool :=
  let (w1, crashed) := checkCrashPoint w src
  if crashed then
    (w1, true)
  else
    let n := w1.nodes[src.toNat]!
    let dstIdx := dst.toNat
    let ord := n.linkSeq[dstIdx]!
    let msg := w1.nextMsg
    let w2 :=
      { modifyNode w1 src (fun nc => { nc with linkSeq := nc.linkSeq.set! dstIdx (ord + 1) }) with
        nextMsg := msg + 1 }
    let w3 := appendRecord mon w2 (mkSend w2.now src dst payload.length.toUInt32 msg (fnv1a payload))
    if isBlocked w3.blocked src dst then
      (appendRecord mon w3 (mkBlocked w3.now src dst msg), false)
    else
      let dropId := makeId .drop src dst ord
      if fires w3.seed w3.filter dropId w3.cfg.dropPpm then
        (appendRecord mon w3 (mkFault w3.now src dst Kind.drop.toUInt8 dropId 0), false)
      else
        let latSpan : UInt64 := (w3.cfg.latencyMaxUs - w3.cfg.latencyMinUs).toUInt64 + 1
        let latId := makeId .latency src dst ord
        let baseDelay := w3.cfg.latencyMinUs.toUInt64 + below (draw w3.seed latId 0) latSpan
        let reorderId := makeId .reorder src dst ord
        let (delay, w4) :=
          if fires w3.seed w3.filter reorderId w3.cfg.reorderPpm then
            let extra := 1 + below (draw w3.seed reorderId 1) w3.cfg.reorderWindowUs.toUInt64
            (baseDelay + extra,
              appendRecord mon w3 (mkFault w3.now src dst Kind.reorder.toUInt8 reorderId extra))
          else
            (baseDelay, w3)
        let w5 := pushEvent w4 (w4.now + delay) (.deliver dst src msg payload)
        let dupId := makeId .duplicate src dst ord
        if fires w5.seed w5.filter dupId w5.cfg.dupPpm then
          let dupDelay := w5.cfg.latencyMinUs.toUInt64 + below (draw w5.seed dupId 1) latSpan
          let w6 := appendRecord mon w5 (mkFault w5.now src dst Kind.duplicate.toUInt8 dupId dupDelay)
          (pushEvent w6 (w6.now + dupDelay) (.deliver dst src msg payload), false)
        else
          (w5, false)

private def execWalBatch {S M : Type} [Inhabited S] (mon : MonitorHook M) (w : World S M)
    (node : NodeId) (file : FileId) (records : List (List UInt8)) (doSync : Bool) :
    World S M × Bool :=
  if records.isEmpty then
    (w, false)
  else
    let n := w.nodes[node.toNat]!
    let fIdx := file.toNat
    let wal := match n.wals[fIdx]! with
      | some existing => existing
      | none =>
          let sr := Wal.scan n.files[fIdx]!.volatile
          { file, endOff := sr.endOff, seq := sr.seq, crc := sr.crc,
            incarnation := if sr.lastIncarnation == 0 then 1 else sr.lastIncarnation }
    let (buf, wal') := Wal.encodeBatch wal records
    let (w1, c1) := execWrite mon w node file wal.endOff buf
    if c1 then
      (w1, true)
    else
      let w2 := modifyNode w1 node (fun nc => { nc with wals := nc.wals.set! fIdx (some wal') })
      if doSync then execFsync mon w2 node file else (w2, false)

private def execOps {S M : Type} [Inhabited S] (mon : MonitorHook M) (w : World S M)
    (node : NodeId) (ops : List Op) : World S M :=
  match ops with
  | [] => w
  | op :: rest =>
      let (w', crashed) := match op with
        | .write file off bytes => execWrite mon w node file off bytes
        | .fsync file => execFsync mon w node file
        | .commit file recs => execWalBatch mon w node file recs true
        | .stage file recs => execWalBatch mon w node file recs false
        | .send dst payload => execSend mon w node dst payload
        | .setTimer timer delay =>
            let n := w.nodes[node.toNat]!
            let tIdx := timer.toNat
            let gen := n.timerGen[tIdx]! + 1
            let w1 := modifyNode w node (fun nc =>
              { nc with timerGen := nc.timerGen.set! tIdx gen })
            let realDelay := timerRealDelay delay n.driftPpm
            (pushEvent w1 (w1.now + realDelay) (.timer node timer gen), false)
        | .cancelTimer timer =>
            let n := w.nodes[node.toNat]!
            let tIdx := timer.toNat
            let gen := n.timerGen[tIdx]! + 1
            (modifyNode w node (fun nc =>
              { nc with timerGen := nc.timerGen.set! tIdx gen }), false)
        | .observe o =>
            (appendRecord mon w (mkObserve w.now node o.tag o.aux o.a o.b), false)
      if crashed then w' else execOps mon w' node rest

/-- Execute `crash(node)` sequence (RFC-0003#crashnode). -/
private def crashNode {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (w : World S M) (node : NodeId) (faultId : UInt64) (atOp : Bool) : World S M :=
  let n0 := w.nodes[node.toNat]!
  let countdown : UInt64 := match n0.armed with
    | some a => a.initialCountdown.toUInt64
    | none => 0
  let w1 := modifyNode w node (fun nc => { nc with dead := true })
  let w2 := appendRecord mon w1 (mkFault w1.now node noNode Kind.crash.toUInt8 faultId countdown)
  let w3 := appendRecord mon w2 (mkCrash w2.now node atOp n0.incarnation)
  -- Resolve pending fragments on files 0..3 in ascending order
  let w4 := (List.range Disk.maxFiles).foldl
    (fun acc fIdx =>
      let nc := acc.nodes[node.toNat]!
      let f := nc.files[fIdx]!
      let (f', faults) := f.crashKeyed acc.seed acc.filter node acc.cfg.diskLosePpm acc.cfg.diskTearPpm
      let acc1 := faults.foldl
        (fun a fe => appendRecord mon a (mkFault a.now node noNode fe.faultKind fe.id fe.param))
        acc
      modifyNode acc1 node (fun c => { c with files := c.files.set! fIdx f' }))
    w3
  -- Optional rollback on file 0
  let n4 := w4.nodes[node.toNat]!
  let (f0', rbFault?) := n4.files[0]!.rollback w4.seed w4.filter node n4.incarnation.toUInt64 w4.cfg.rollbackPpm
  let w5 := match rbFault? with
    | none => w4
    | some fe =>
        let w4' := modifyNode w4 node (fun c => { c with files := c.files.set! 0 f0' })
        appendRecord mon w4' (mkFault w4'.now node noNode fe.faultKind fe.id fe.param)
  -- Call on_crash, bump all timer_gen, clear up/dead/armed, increment incarnation, schedule Boot
  let w6 := modifyNode w5 node (fun nc =>
    { nc with
      protoState := proto.onCrash nc.protoState
      timerGen := nc.timerGen.map (· + 1)
      wals := Array.replicate 4 none
      up := false
      dead := false
      armed := none
      incarnation := nc.incarnation + 1 })
  let downtime := 1 + below (draw w6.seed faultId 3) w6.cfg.downtimeMaxUs.toUInt64
  pushEvent w6 (w6.now + downtime) (.boot node)

/-- Invoke one protocol handler on `node`, running `crashNode` if `dead` afterwards. -/
private def runHandler {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (w : World S M) (node : NodeId) (ev : ProtoEvent) : World S M :=
  let n := w.nodes[node.toNat]!
  let ctx : ProtocolCtx := {
    node
    nodes := w.cfg.nodes
    monoUs := nodeMonoUs w.now n.bootTime n.driftPpm
    wallUs := nodeWallUs w.now n.driftPpm n.wallOffset
    files := n.files
    rng := n.rng
  }
  let (st', rng', ops) := proto.handle ctx n.protoState ev
  let w1 := modifyNode w node (fun nc => { nc with protoState := st', rng := rng' })
  let w2 := execOps mon w1 node ops
  let n2 := w2.nodes[node.toNat]!
  if n2.dead then
    let fid := match n2.armed with
      | some a => a.fault
      | none => 0
    crashNode proto mon w2 node fid true
  else
    w2

private def computePartitionBlocked (nodes : Nat) (mask : Nat) (asym : Bool) : UInt64 :=
  (List.range nodes).foldl
    (fun acc src =>
      (List.range nodes).foldl
        (fun acc2 dst =>
          let srcIn := ((mask >>> src) &&& 1) != 0
          let dstIn := ((mask >>> dst) &&& 1) != 0
          if srcIn && !dstIn then
            let b1 := acc2 ||| ((1 : UInt64) <<< (src * 8 + dst).toUInt64)
            if asym then b1 else b1 ||| ((1 : UInt64) <<< (dst * 8 + src).toUInt64)
          else
            acc2)
        acc)
    0

/-- Dispatch one popped scheduler event (RFC-0003#dispatch). -/
private def dispatch {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (w : World S M) (ev : Event) : World S M :=
  match ev with
  | .epoch e =>
      let w0 := { w with blocked := 0 }
      let nNodes := w0.cfg.nodes.toNat
      let w1 :=
        if e > 0 && nNodes ≥ 2 then
          let partId := makeId .partition 0 0 e
          if fires w0.seed w0.filter partId w0.cfg.partitionPpm then
            let span : UInt64 := ((1 : UInt64) <<< nNodes.toUInt64) - 2
            let mask : Nat := 1 + (below (draw w0.seed partId 1) span).toNat
            let asym : Bool := chance (draw w0.seed partId 2) w0.cfg.partitionAsymPpm
            let blk := computePartitionBlocked nNodes mask asym
            let w0' := { w0 with blocked := blk }
            appendRecord mon w0' (mkFault w0'.now noNode noNode Kind.partition.toUInt8 partId blk)
          else
            w0
        else
          w0
      let w2 := appendRecord mon w1 (mkEpoch w1.now e w1.blocked)
      let w3 :=
        if e > 0 then
          (List.range nNodes).foldl
            (fun acc idx =>
              let node : UInt8 := idx.toUInt8
              let crashId := makeId .crash node 0 e
              let acc1 :=
                if fires acc.seed acc.filter crashId acc.cfg.crashPpm then
                  let off := below (draw acc.seed crashId 1) acc.cfg.epochUs.toUInt64
                  let cd := (below (draw acc.seed crashId 2) 8).toUInt32
                  pushEvent acc (acc.now + off) (.armCrash node crashId cd)
                else
                  acc
              let jumpId := makeId .clockJump node 0 e
              if fires acc1.seed acc1.filter jumpId acc1.cfg.clockJumpPpm then
                let off := below (draw acc1.seed jumpId 1) acc1.cfg.epochUs.toUInt64
                let jMax : Nat := acc1.cfg.clockJumpMaxUs.toNat
                let amt : Int := (below (draw acc1.seed jumpId 2) (2 * jMax + 1).toUInt64).toNat - jMax
                pushEvent acc1 (acc1.now + off) (.jump node jumpId amt)
              else
                acc1)
            w2
        else
          w2
      pushEvent w3 (w3.now + w3.cfg.epochUs.toUInt64) (.epoch (e + 1))

  | .armCrash node fault countdown =>
      let n := w.nodes[node.toNat]!
      if !n.up || n.armed.isSome then
        w
      else if countdown == 0 then
        let w1 := modifyNode w node (fun nc =>
          { nc with armed := some { fault, countdown := 0, initialCountdown := 0 } })
        crashNode proto mon w1 node fault false
      else
        modifyNode w node (fun nc =>
          { nc with armed := some { fault, countdown, initialCountdown := countdown } })

  | .jump node fault amount =>
      let w1 := modifyNode w node (fun nc => { nc with wallOffset := nc.wallOffset + amount })
      appendRecord mon w1 (mkFault w1.now node noNode Kind.clockJump.toUInt8 fault (intToU64 amount))

  | .boot node =>
      let n := w.nodes[node.toNat]!
      let rng := NodeRng.init w.seed node n.incarnation.toUInt64
      let w1 := modifyNode w node (fun nc =>
        { nc with up := true, bootTime := w.now, rng })
      let w2 := appendRecord mon w1 (mkBoot w1.now node n.incarnation)
      runHandler proto mon w2 node .boot

  | .deliver dst src msg payload =>
      let n := w.nodes[dst.toNat]!
      if !n.up then
        appendRecord mon w (mkDiscard w.now dst src msg)
      else
        let w1 := appendRecord mon w (mkDeliver w.now dst src payload.length.toUInt32 msg (fnv1a payload))
        runHandler proto mon w1 dst (.message src payload)

  | .timer node timerId gen =>
      let n := w.nodes[node.toNat]!
      if !n.up || n.timerGen[timerId.toNat]! != gen then
        w
      else
        let w1 := appendRecord mon w (mkTimer w.now node timerId)
        runHandler proto mon w1 node (.timer timerId)

  | .request id =>
      let arg := draw w.seed (makeId .requestArg 0 0 id.toUInt64) 0
      let w1 := (List.range w.cfg.nodes.toNat).foldl
        (fun acc idx =>
          if acc.violated then acc
          else
            let node : UInt8 := idx.toUInt8
            if acc.nodes[idx]!.up then
              let acc1 := appendRecord mon acc (mkRequest acc.now node id.toUInt64 arg)
              runHandler proto mon acc1 node (.request id arg)
            else
              acc)
        w
      if w1.violated then w1
      else pushEvent w1 (w1.now + w1.cfg.clientIntervalUs.toUInt64) (.request (id + 1))

private def initWorld {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (cfg : Config) (seed : UInt64) (filter : FaultFilter) : World S M :=
  let nNodes := cfg.nodes.toNat
  let baseNodes := Array.replicate nNodes ({ protoState := proto.initState } : NodeCore S)
  let w0 : World S M := {
    cfg, seed, filter
    nodes := baseNodes
    monitor := mon.init
  }
  -- 1. Per-node drift
  let dMax : Nat := cfg.clockDriftPpm.toNat
  let w1 := (List.range nNodes).foldl
    (fun acc idx =>
      let node : UInt8 := idx.toUInt8
      let driftId := makeId .drift node 0 0
      if dMax > 0 && filter.allows driftId then
        let d : Int := (below (draw seed driftId 0) (2 * dMax + 1).toUInt64).toNat - dMax
        let acc1 := modifyNode acc node (fun nc => { nc with driftPpm := d })
        if d != 0 then
          appendRecord mon acc1 (mkFault 0 node noNode Kind.drift.toUInt8 driftId (intToU64 d))
        else
          acc1
      else
        acc)
    w0
  -- 2. Push Epoch 0
  let w2 := pushEvent w1 0 (.epoch 0)
  -- 3. Push Boot for each node in ascending order
  let w3 := (List.range nNodes).foldl
    (fun acc idx => pushEvent acc 0 (.boot idx.toUInt8))
    w2
  -- 4. Push Request 0 if client_interval_us > 0
  if cfg.clientIntervalUs > 0 then
    pushEvent w3 cfg.clientIntervalUs.toUInt64 (.request 0)
  else
    w3

private def loop {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (w : World S M) (remaining : Nat) : World S M × Log.EndReason :=
  match w.queue.pop? with
  | none => (w, .quiescent)
  | some (entry, q') =>
      match remaining with
      | 0 => (w, .budget)
      | rem + 1 =>
          if entry.time ≥ maxVirtualUs then
            (w, .budget)
          else
            let w1 := { w with now := entry.time, steps := w.steps + 1, queue := q' }
            let w2 := dispatch proto mon w1 entry.event
            if w2.violated then
              (w2, .violation)
            else
              loop proto mon w2 rem

/-- Finalize a run by appending `DiskImage` for each `(node, file)` and `End`. -/
private def finalizeRun {S M : Type} [Inhabited S] (w : World S M) (reason : Log.EndReason) : RunOutput :=
  let nNodes := w.cfg.nodes.toNat
  let recs1 := (List.range nNodes).foldl
    (fun acc nIdx =>
      (List.range Disk.maxFiles).foldl
        (fun acc2 fIdx =>
          let img := w.nodes[nIdx]!.files[fIdx]!.durable
          acc2.push (mkDiskImage w.now nIdx.toUInt8 fIdx.toUInt8 img.length.toUInt64 (fnv1a img)))
        acc)
    w.records
  let beforeEnd := recs1.size.toUInt64
  let recsFinal := recs1.push (mkEnd w.now reason w.steps beforeEnd)
  let flags : UInt16 := match w.filter with
    | .all => 0
    | .only _ => flagFilterActive
  let header : Log.Header := { version := logVersion, flags, seed := w.seed, config := w.cfg }
  let recList := recsFinal.toList
  let logBytes := encodeLog { header, records := recList }
  { header
    records := recList
    endReason := reason
    steps := w.steps
    virtualUs := w.now
    logBytes
    traceHash := traceHash logBytes }

/-- Total simulation entry point (RFC-0003#main-loop). -/
def run {S M : Type} [Inhabited S] (proto : ProtocolImpl S) (mon : MonitorHook M)
    (cfg : Config) (seed : UInt64) (filter : FaultFilter := .all) : RunOutput :=
  let w0 := initWorld proto mon cfg seed filter
  let (wFinal, reason) := loop proto mon w0 cfg.maxEvents.toNat
  finalizeRun wFinal reason

-- Unit test guards required by issue #14:
private def silentProto : ProtocolImpl Unit :=
  { initState := ()
    handle := fun ctx _ _ => ((), ctx.rng, []) }

-- 1. Hand-written expected log for a 2-event run (1-node calm config, maxEvents = 2: Epoch 0 + Boot 0)
#guard
  let cfg : Config := { Config.profile .calm .echo with nodes := 1, maxEvents := 2, clientIntervalUs := 0 }
  let out := run silentProto noopMonitor cfg 0 .all
  let emptyHash := fnv1a []
  let expected : List Log.Record := [
    mkEpoch 0 0 0,
    mkBoot 0 0 0,
    mkDiskImage 0 0 0 0 emptyHash,
    mkDiskImage 0 0 1 0 emptyHash,
    mkDiskImage 0 0 2 0 emptyHash,
    mkDiskImage 0 0 3 0 emptyHash,
    mkEnd 0 .budget 2 6
  ]
  out.records == expected && out.endReason == .budget && out.steps == 2

-- 2. A config with all fault rates at zero records no Fault
#guard
  let cfg : Config := { Config.profile .calm .echo with maxEvents := 50 }
  let out := run silentProto noopMonitor cfg 7 .all
  out.records.all (fun r => r.kind != .fault)

-- 3. nodes = 1 never partitions even with partitionPpm = 1_000_000
#guard
  let cfg : Config := { Config.profile .calm .echo with
    nodes := 1, maxEvents := 30, partitionPpm := 1000000, clientIntervalUs := 0 }
  let out := run silentProto noopMonitor cfg 42 .all
  out.records.all (fun r => !(r.kind == .fault && r.tag == Kind.partition.toUInt8))
    && out.records.all (fun r => !(r.kind == .epoch && r.b != 0))

end Bloodline.Engine
