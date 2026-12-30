import Bloodline.Bits
import Bloodline.Wal
import Bloodline.Engine
import Bloodline.Monitor

namespace Bloodline.Raft

open Bloodline.Bits
open Bloodline.Engine
open Bloodline.Monitor

-- RFC-0009 constants
def tMin : UInt64 := 150000
def heartbeatUs : UInt64 := 50000
def maxEntries : Nat := 16
def driftBound : UInt64 := 100000
def leaseUs : UInt64 := tMin * (1000000 - driftBound) / (1000000 + driftBound)
def noopId : UInt32 := 0xFFFFFFFF
def maxLogEntries : Nat := 100000
def timerElection : TimerId := 0
def timerHeartbeat : TimerId := 1

#guard leaseUs == 122727

/-- Planted bug modes (RFC-0009#bug-modes). -/
inductive RaftBug where
  | none
  | voteAmnesia
  | ackBeforeFsync
  deriving Repr, DecidableEq, Inhabited

def RaftBug.fromUInt8 : UInt8 → RaftBug
  | 1 => .voteAmnesia
  | 2 => .ackBeforeFsync
  | _ => .none

/-- Node role in Raft. -/
inductive Role where
  | follower
  | candidate
  | leader
  deriving Repr, DecidableEq, Inhabited

/-- One replicated log entry (1-indexed in Raft, stored 0-indexed in `List LogEntry`). -/
structure LogEntry where
  term : UInt32
  id   : UInt32
  arg  : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- Command digest for `EntryAppended` and `EntryCommitted` observations (OBS-1). -/
def entryDigest (e : LogEntry) : UInt64 :=
  fnv1a (encodeU32LE e.id ++ encodeU64LE e.arg)

/-- WAL record payloads persisted on file 0 (RFC-0009#log-records). -/
inductive WalRecord where
  | hardState (term : UInt32) (votedFor : Option UInt8)
  | append (index : UInt64) (entry : LogEntry)
  | truncate (fromIdx : UInt64)
  deriving Repr, DecidableEq

/-- Encode a Raft WAL record to little-endian bytes. -/
def encodeWalRecord : WalRecord → List UInt8
  | .hardState term votedFor =>
      1 :: (encodeU32LE term ++ [votedFor.getD 255])
  | .append index e =>
      2 :: (encodeU64LE index ++ encodeU32LE e.term ++ encodeU32LE e.id ++ encodeU64LE e.arg)
  | .truncate fromIdx =>
      3 :: encodeU64LE fromIdx

/-- Decode a Raft WAL record from little-endian bytes. -/
def decodeWalRecord : List UInt8 → Option WalRecord
  | 1 :: rest =>
      if rest.length != 5 then none
      else do
        let term ← decodeU32LE (rest.take 4)
        let vfByte := rest.getD 4 255
        let vf := if vfByte == 255 then none else some vfByte
        pure (.hardState term vf)
  | 2 :: rest =>
      if rest.length != 24 then none
      else do
        let index ← decodeU64LE (rest.take 8)
        let term  ← decodeU32LE ((rest.drop 8).take 4)
        let id    ← decodeU32LE ((rest.drop 12).take 4)
        let arg   ← decodeU64LE ((rest.drop 16).take 8)
        pure (.append index { term, id, arg })
  | 3 :: rest =>
      if rest.length != 8 then none
      else do
        let fromIdx ← decodeU64LE rest
        pure (.truncate fromIdx)
  | _ => none

/-- Raft wire messages (RFC-0009#messages). -/
inductive Message where
  | requestVote (term : UInt32) (lastIndex : UInt64) (lastTerm : UInt32)
  | voteReply (term : UInt32) (granted : Bool)
  | appendEntries (term : UInt32) (prevIndex : UInt64) (prevTerm : UInt32)
      (commit : UInt64) (sentAt : UInt64) (entries : List LogEntry)
  | appendReply (term : UInt32) (ok : Bool) (matchIndex : UInt64) (sentAt : UInt64)
  deriving Repr, DecidableEq

private def encodeEntry (e : LogEntry) : List UInt8 :=
  encodeU32LE e.term ++ encodeU32LE e.id ++ encodeU64LE e.arg

private def decodeEntries : Nat → List UInt8 → Option (List LogEntry)
  | 0, [] => some []
  | 0, _ :: _ => none
  | count + 1, bs =>
      if bs.length < 16 then none
      else do
        let term ← decodeU32LE (bs.take 4)
        let id   ← decodeU32LE ((bs.drop 4).take 4)
        let arg  ← decodeU64LE ((bs.drop 8).take 8)
        let tail ← decodeEntries count (bs.drop 16)
        pure ({ term, id, arg } :: tail)

/-- Encode a Raft message to little-endian wire bytes. -/
def encodeMessage : Message → List UInt8
  | .requestVote term lastIndex lastTerm =>
      1 :: (encodeU32LE term ++ encodeU64LE lastIndex ++ encodeU32LE lastTerm)
  | .voteReply term granted =>
      2 :: (encodeU32LE term ++ [if granted then 1 else 0])
  | .appendEntries term prevIndex prevTerm commit sentAt entries =>
      3 :: (encodeU32LE term
        ++ encodeU64LE prevIndex
        ++ encodeU32LE prevTerm
        ++ encodeU64LE commit
        ++ encodeU64LE sentAt
        ++ [entries.length.toUInt8]
        ++ entries.flatMap encodeEntry)
  | .appendReply term ok matchIndex sentAt =>
      4 :: (encodeU32LE term
        ++ [if ok then 1 else 0]
        ++ encodeU64LE matchIndex
        ++ encodeU64LE sentAt)

/-- Decode a Raft message from little-endian wire bytes. -/
def decodeMessage : List UInt8 → Option Message
  | 1 :: rest =>
      if rest.length != 16 then none
      else do
        let term      ← decodeU32LE (rest.take 4)
        let lastIndex ← decodeU64LE ((rest.drop 4).take 8)
        let lastTerm  ← decodeU32LE ((rest.drop 12).take 4)
        pure (.requestVote term lastIndex lastTerm)
  | 2 :: rest =>
      if rest.length != 5 then none
      else do
        let term ← decodeU32LE (rest.take 4)
        pure (.voteReply term (rest.getD 4 0 != 0))
  | 3 :: rest =>
      if rest.length < 33 then none
      else do
        let term      ← decodeU32LE (rest.take 4)
        let prevIndex ← decodeU64LE ((rest.drop 4).take 8)
        let prevTerm  ← decodeU32LE ((rest.drop 12).take 4)
        let commit    ← decodeU64LE ((rest.drop 16).take 8)
        let sentAt    ← decodeU64LE ((rest.drop 24).take 8)
        let count     := (rest.getD 32 0).toNat
        let entries   ← decodeEntries count (rest.drop 33)
        pure (.appendEntries term prevIndex prevTerm commit sentAt entries)
  | 4 :: rest =>
      if rest.length != 21 then none
      else do
        let term       ← decodeU32LE (rest.take 4)
        let ok         := rest.getD 4 0 != 0
        let matchIndex ← decodeU64LE ((rest.drop 5).take 8)
        let sentAt     ← decodeU64LE ((rest.drop 13).take 8)
        pure (.appendReply term ok matchIndex sentAt)
  | _ => none

/-- Static parameters for a Raft node. -/
structure Params where
  id    : NodeId
  nodes : UInt8
  bug   : RaftBug := .none
  deriving Repr, DecidableEq, Inhabited

/-- Persistent subset of node state, reconstructed by replaying WAL records. -/
structure Persistent where
  term     : UInt32 := 0
  votedFor : Option NodeId := none
  log      : List LogEntry := []
  deriving Repr, DecidableEq, Inhabited

/-- Replay a single WAL record onto `Persistent` state. -/
def applyWalRecord (p : Persistent) : WalRecord → Persistent
  | .hardState term votedFor => { p with term, votedFor }
  | .append _ e => { p with log := p.log ++ [e] }
  | .truncate fromIdx =>
      let keep := if fromIdx == 0 then 0 else (fromIdx - 1).toNat
      { p with log := p.log.take keep }

/-- Replay a list of WAL records onto empty persistent state. -/
def replayWal (recs : List WalRecord) : Persistent :=
  recs.foldl applyWalRecord {}

/-- Full per-node Raft state (RFC-0009#state). -/
structure NodeState where
  term              : UInt32 := 0
  votedFor          : Option NodeId := none
  log               : List LogEntry := []
  role              : Role := .follower
  commit            : UInt64 := 0
  applied           : UInt64 := 0
  votes             : UInt8 := 0
  nextIdx           : Array UInt64 := Array.replicate 8 1
  matched           : Array UInt64 := Array.replicate 8 0
  ackSentAt         : Array (Option UInt64) := Array.replicate 8 none
  lastLeaderContact : Option UInt64 := none
  leaseExpiresUs    : Option UInt64 := none
  kv                : Array UInt64 := Array.replicate 4 0
  proposed          : List (UInt64 × UInt32) := []
  deriving Repr, DecidableEq, Inhabited

/-- Pure inputs to `Raft.handle` (RFC-0011#protocol-as-a-pure-step-function). -/
inductive Input where
  | boot (records : List WalRecord)
  | msg (fromNode : NodeId) (m : Message)
  | timer (tid : TimerId)
  | request (id : UInt32) (arg : UInt64)
  deriving Repr, DecidableEq

/-- 1-based log lookup (`index = 0` returns `none`). -/
def logAt (log : List LogEntry) (index : UInt64) : Option LogEntry :=
  if index == 0 then none else log[(index - 1).toNat]?

/-- Term of entry at 1-based `index` (`0` if out of bounds or `index == 0`). -/
def termAt (log : List LogEntry) (index : UInt64) : UInt32 :=
  match logAt log index with
  | some e => e.term
  | none => 0

def lastLogIndex (log : List LogEntry) : UInt64 :=
  log.length.toUInt64

def lastLogTerm (log : List LogEntry) : UInt32 :=
  termAt log (lastLogIndex log)

def majority (nodes : UInt8) : Nat :=
  nodes.toNat / 2 + 1

private def popcount8 (mask : UInt8) : Nat :=
  (List.range 8).foldl (fun acc b => if ((mask >>> b.toUInt8) &&& 1) != 0 then acc + 1 else acc) 0

private def setBit8 (mask : UInt8) (bit : UInt8) : UInt8 :=
  mask ||| ((1 : UInt8) <<< bit)

private def isUpToDate (candLastTerm : UInt32) (candLastIdx : UInt64)
    (myLastTerm : UInt32) (myLastIdx : UInt64) : Bool :=
  candLastTerm > myLastTerm || (candLastTerm == myLastTerm && candLastIdx ≥ myLastIdx)

private def leaseValidAt (s : NodeState) (now : UInt64) : Bool :=
  match s.leaseExpiresUs with
  | some exp => now ≤ exp
  | none => false

private def peers (cfg : Params) : List NodeId :=
  (List.range cfg.nodes.toNat).filterMap (fun idx =>
    let p := idx.toUInt8
    if p == cfg.id then none else some p)

private def electionDelay (rand : Nat → Nat) : UInt64 :=
  tMin + (rand tMin.toNat).toUInt64

/-- Apply committed entries up to `s.commit` onto `kv` and emit `RequestAcked` for leader-proposed writes. -/
private def applyCommitted (s : NodeState) (isLeader : Bool) : NodeState × List Observation :=
  let rec go (st : NodeState) (obs : List Observation) (fuel : Nat) : NodeState × List Observation :=
    match fuel with
    | 0 => (st, obs.reverse)
    | k + 1 =>
        if st.applied ≥ st.commit then
          (st, obs.reverse)
        else
          let idx := st.applied + 1
          match logAt st.log idx with
          | none => (st, obs.reverse)
          | some e =>
              let kv' :=
                if e.id != noopId && (e.arg &&& 1) == 0 then
                  let key := ((e.arg >>> 1) &&& 3).toNat
                  st.kv.set! key (e.arg >>> 3)
                else
                  st.kv
              let obs' :=
                if isLeader && e.id != noopId && (e.arg &&& 1) == 0 then
                  match st.proposed.find? (fun p => p.1 == idx && p.2 == e.id) with
                  | some _ => obsRequestAcked e.id idx :: obs
                  | none => obs
                else
                  obs
              go { st with applied := idx, kv := kv' } obs' k
  go s [] (s.commit - s.applied).toNat

/-- Emit `EntryCommitted` observations for indices `oldCommit + 1 .. newCommit`. -/
private def commitObservations (log : List LogEntry) (oldCommit newCommit : UInt64) : List Observation :=
  let count := if newCommit > oldCommit then (newCommit - oldCommit).toNat else 0
  (List.range count).filterMap (fun off =>
    let idx := oldCommit + 1 + off.toUInt64
    match logAt log idx with
    | some e => some (obsEntryCommitted e.term idx (entryDigest e))
    | none => none)

/-- Build one `AppendEntries` message for peer `p`. -/
private def buildAppendEntries (s : NodeState) (now : UInt64) (p : NodeId) : Message :=
  let ni := s.nextIdx[p.toNat]!
  let prevIndex := if ni > 0 then ni - 1 else 0
  let prevTerm := termAt s.log prevIndex
  let startPos := if ni > 0 then (ni - 1).toNat else 0
  let entries := (s.log.drop startPos).take maxEntries
  .appendEntries s.term prevIndex prevTerm s.commit now entries

/-- Compute highest index `> s.commit` replicated on a majority whose term equals `s.term` (Rule 7, Figure 8). -/
private def computeNewCommit (cfg : Params) (s : NodeState) : UInt64 :=
  let lastIdx := lastLogIndex s.log
  let maj := majority cfg.nodes
  let countReplicas (idx : UInt64) : Nat :=
    (List.range cfg.nodes.toNat).foldl
      (fun acc p =>
        let m := if p.toUInt8 == cfg.id then lastIdx else s.matched[p]!
        if m ≥ idx then acc + 1 else acc)
      0
  let rec scan (idx : UInt64) (best : UInt64) (fuel : Nat) : UInt64 :=
    match fuel with
    | 0 => best
    | k + 1 =>
        let nextBest :=
          if termAt s.log idx == s.term && countReplicas idx ≥ maj then idx else best
        scan (idx + 1) nextBest k
  if lastIdx > s.commit then
    scan (s.commit + 1) s.commit (lastIdx - s.commit).toNat
  else
    s.commit

/-- Compute the `majority`-th newest `sentAt` timestamp for lease renewal (Rule 8). -/
private def computeLeaseBase (cfg : Params) (s : NodeState) (now : UInt64) : Option UInt64 :=
  let peerTimes := (peers cfg).filterMap (fun p => s.ackSentAt[p.toNat]!)
  let allTimes := now :: peerTimes
  let sorted := allTimes.mergeSort (fun a b => a ≥ b)
  sorted[majority cfg.nodes - 1]?

/-- Structured output of a single Raft handler step, ensuring `handle_shape` by construction. -/
structure StepOut where
  state    : NodeState
  walOps   : List WalRecord := []
  staged   : Bool := false
  sends    : List (NodeId × Message) := []
  timers   : List Op := []
  observes : List Observation := []
  deriving Repr

/-- Convert `StepOut` into the ordered `List Op` (observations, single WAL batch, sends, timers). -/
def StepOut.toOps (out : StepOut) : List Op :=
  let obsOps := out.observes.map Op.observe
  let walOp :=
    if out.walOps.isEmpty then
      []
    else
      let payloads := out.walOps.map encodeWalRecord
      [if out.staged then Op.stage 0 payloads else Op.commit 0 payloads]
  let sendOps := out.sends.map (fun (dst, m) => Op.send dst (encodeMessage m))
  obsOps ++ walOp ++ sendOps ++ out.timers

private def hasElectionTimer (timers : List Op) : Bool :=
  timers.any (fun op => match op with | .setTimer tid _ => tid == timerElection | _ => false)

private def armElectionOnce (timers : List Op) (rand : Nat → Nat) : List Op :=
  if hasElectionTimer timers then timers else timers ++ [Op.setTimer timerElection (electionDelay rand)]

/-- Step down to follower on discovering a higher term (Rule 4 & Rule 13). -/
private def stepDown (s : NodeState) (newTerm : UInt32) (rand : Nat → Nat) :
    NodeState × List WalRecord × List Observation × List Op :=
  let wasLeader := s.role == .leader
  let s' : NodeState := {
    s with
    term := newTerm
    votedFor := none
    role := .follower
    votes := 0
    leaseExpiresUs := none
    proposed := []
  }
  let walRecs := [WalRecord.hardState newTerm none]
  let obs := if wasLeader then [obsSteppedDown s.term] else []
  let timers :=
    if wasLeader then
      [Op.cancelTimer timerHeartbeat, Op.setTimer timerElection (electionDelay rand)]
    else
      []
  (s', walRecs, obs, timers)

/-- Merge incoming `AppendEntries` entries starting at `prevIndex + 1` (Rule 6). -/
private def mergeEntries (log : List LogEntry) (prevIndex : UInt64) (incoming : List LogEntry) :
    List LogEntry × List WalRecord × List Observation × Bool :=
  let rec go (curLog : List LogEntry) (idx : UInt64) (rem : List LogEntry)
      (walRev : List WalRecord) (obsRev : List Observation) (didAppend : Bool) :
      List LogEntry × List WalRecord × List Observation × Bool :=
    match rem with
    | [] => (curLog, walRev.reverse, obsRev.reverse, didAppend)
    | e :: rest =>
        match logAt curLog idx with
        | some existing =>
            if existing.term == e.term then
              go curLog (idx + 1) rest walRev obsRev didAppend
            else
              -- Conflict: truncate from `idx`, then append `e` and all remaining entries
              let truncated := curLog.take (idx - 1).toNat
              let wal1 := WalRecord.truncate idx :: walRev
              let obs1 := obsLogTruncated idx :: obsRev
              let (finalLog, wal2, obs2) := (e :: rest).foldl
                (fun (accLog, accW, accO) ent =>
                  let nextIdx := (accLog.length + 1).toUInt64
                  (accLog ++ [ent],
                    WalRecord.append nextIdx ent :: accW,
                    obsEntryAppended ent.term nextIdx (entryDigest ent) :: accO))
                (truncated, wal1, obs1)
              (finalLog, wal2.reverse, obs2.reverse, true)
        | none =>
            let nextLog := curLog ++ [e]
            let wal1 := WalRecord.append idx e :: walRev
            let obs1 := obsEntryAppended e.term idx (entryDigest e) :: obsRev
            go nextLog (idx + 1) rest wal1 obs1 true
  go log (prevIndex + 1) incoming [] [] false

/-- Core structured step function for Raft (Rules 1–14 + `VoteAmnesia` and `AckBeforeFsync`). -/
def handleOut (cfg : Params) (s : NodeState) (now : UInt64) (rand : Nat → Nat) :
    Input → StepOut
  -- Rule 1: Boot
  | .boot recs =>
      let pers := replayWal recs
      let obs := pers.log.zipIdx.map (fun (e, i) =>
        obsEntryAppended e.term (i + 1).toUInt64 (entryDigest e))
      let st : NodeState := {
        term := pers.term
        votedFor := pers.votedFor
        log := pers.log
        role := .follower
        lastLeaderContact := some 0
      }
      { state := st
        observes := obs
        timers := [Op.setTimer timerElection (electionDelay rand)] }

  -- Rule 3 & Rule 11/13: Timers
  | .timer tid =>
      if tid == timerElection then
        if s.role == .leader then
          { state := s }
        else
          let newTerm := s.term + 1
          let st : NodeState := {
            s with
            term := newTerm
            votedFor := some cfg.id
            role := .candidate
            votes := setBit8 0 cfg.id
            leaseExpiresUs := none
            proposed := []
          }
          let req := Message.requestVote newTerm (lastLogIndex st.log) (lastLogTerm st.log)
          let sends := (peers cfg).map (fun p => (p, req))
          { state := st
            walOps := [.hardState newTerm (some cfg.id)]
            staged := cfg.bug == .voteAmnesia
            sends
            timers := [Op.setTimer timerElection (electionDelay rand)] }
      else if tid == timerHeartbeat then
        if s.role != .leader then
          { state := s }
        else
          let sends := (peers cfg).map (fun p => (p, buildAppendEntries s now p))
          { state := s
            sends
            timers := [Op.setTimer timerHeartbeat heartbeatUs] }
      else
        { state := s }

  -- Rules 7, 9, 10, 11: Client request
  | .request reqId arg =>
      if s.role != .leader then
        { state := s }
      else if (arg &&& 1) == 1 then
        -- Rule 9: local lease read
        let hasOwnTermCommit :=
          s.commit > 0 && (logAt s.log s.commit).map (·.term) == some s.term
        if leaseValidAt s now && hasOwnTermCommit then
          { state := s, observes := [obsReadServed reqId s.applied] }
        else
          { state := s }
      else
        -- Write request (respect MAX_LOG_ENTRIES cap)
        if s.log.length ≥ maxLogEntries then
          { state := s }
        else
          let entry : LogEntry := { term := s.term, id := reqId, arg }
          let newIdx := (s.log.length + 1).toUInt64
          let st : NodeState := {
            s with
            log := s.log ++ [entry]
            proposed := (newIdx, reqId) :: s.proposed
          }
          let sends := (peers cfg).map (fun p => (p, buildAppendEntries st now p))
          { state := st
            walOps := [.append newIdx entry]
            sends
            observes := [obsEntryAppended entry.term newIdx (entryDigest entry)] }

  -- Messages
  | .msg fromNode m =>
      match m with
      -- Rules 2, 4, 12, 13: RequestVote
      | .requestVote term candLastIdx candLastTerm =>
          -- Rule 2: vote withholding for lease safety
          let withinContact := match s.lastLeaderContact with
            | some t => now - t < tMin
            | none => false
          if withinContact || (s.role == .leader && leaseValidAt s now) then
            { state := s }
          else if term < s.term then
            { state := s, sends := [(fromNode, .voteReply s.term false)] }
          else
            let (s1, wal1, obs1, timers1) :=
              if term > s.term then stepDown s term rand else (s, [], [], [])
            let canVote :=
              (s1.votedFor == none || s1.votedFor == some fromNode)
                && isUpToDate candLastTerm candLastIdx (lastLogTerm s1.log) (lastLogIndex s1.log)
            if canVote then
              let s2 := { s1 with votedFor := some fromNode }
              let changed := s2.term != s.term || s2.votedFor != s.votedFor
              let wal2 := if changed then [WalRecord.hardState s2.term (some fromNode)] else []
              let timers2 := armElectionOnce timers1 rand
              { state := s2
                walOps := wal2
                staged := cfg.bug == .voteAmnesia && !wal2.isEmpty
                sends := [(fromNode, .voteReply s2.term true)]
                timers := timers2
                observes := obs1 }
            else
              { state := s1
                walOps := wal1
                staged := cfg.bug == .voteAmnesia && !wal1.isEmpty
                sends := [(fromNode, .voteReply s1.term false)]
                timers := timers1
                observes := obs1 }

      -- Rules 4, 5, 11, 13: VoteReply
      | .voteReply term granted =>
          if term > s.term then
            let (s1, wal1, obs1, timers1) := stepDown s term rand
            { state := s1
              walOps := wal1
              staged := cfg.bug == .voteAmnesia && !wal1.isEmpty
              timers := timers1
              observes := obs1 }
          else if s.role != .candidate || term != s.term || !granted then
            { state := s }
          else
            let newVotes := setBit8 s.votes fromNode
            let s1 := { s with votes := newVotes }
            if popcount8 newVotes ≥ majority cfg.nodes then
              -- Rule 5: Become leader, append no-op, persist (always synced), replicate
              let preNoopLast := lastLogIndex s1.log
              let noopEntry : LogEntry := { term := s1.term, id := noopId, arg := 0 }
              let noopIdx := preNoopLast + 1
              let st : NodeState := {
                s1 with
                role := .leader
                log := s1.log ++ [noopEntry]
                nextIdx := Array.replicate 8 (preNoopLast + 1)
                matched := Array.replicate 8 0
                ackSentAt := Array.replicate 8 none
                leaseExpiresUs := none
                proposed := []
              }
              let sends := (peers cfg).map (fun p => (p, buildAppendEntries st now p))
              { state := st
                walOps := [.append noopIdx noopEntry]
                staged := false
                sends
                timers := [Op.cancelTimer timerElection, Op.setTimer timerHeartbeat heartbeatUs]
                observes := [
                  obsLeaderElected st.term,
                  obsEntryAppended noopEntry.term noopIdx (entryDigest noopEntry)
                ] }
            else
              { state := s1 }

      -- Rules 4, 6, 12, 13: AppendEntries
      | .appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          if term < s.term then
            { state := s, sends := [(fromNode, .appendReply s.term false 0 sentAt)] }
          else
            let (s1, wal1, obs1, timers1) :=
              if term > s.term then stepDown s term rand else (s, [], [], [])
            let s2 : NodeState := {
              s1 with
              role := .follower
              lastLeaderContact := some now
            }
            let timers2 := armElectionOnce timers1 rand
            let prevOk :=
              prevIndex == 0 || (logAt s2.log prevIndex).map (·.term) == some prevTerm
            if !prevOk then
              let hint := min (prevIndex - 1) (lastLogIndex s2.log)
              { state := s2
                walOps := wal1
                staged := cfg.bug == .voteAmnesia && !wal1.isEmpty
                sends := [(fromNode, .appendReply s2.term false hint sentAt)]
                timers := timers2
                observes := obs1 }
            else
              let (newLog, walLog, obsLog, didAppend) := mergeEntries s2.log prevIndex entries
              let matchIdx := prevIndex + entries.length.toUInt64
              let newCommit :=
                if leaderCommit > s2.commit then max s2.commit (min leaderCommit matchIdx)
                else s2.commit
              let obsCommit := commitObservations newLog s2.commit newCommit
              let s3 := { s2 with log := newLog, commit := newCommit }
              let (s4, obsAck) := applyCommitted s3 false
              let allWal := wal1 ++ walLog
              let isStaged :=
                (cfg.bug == .ackBeforeFsync && didAppend)
                  || (cfg.bug == .voteAmnesia && !wal1.isEmpty && walLog.isEmpty)
              { state := s4
                walOps := allWal
                staged := isStaged
                sends := [(fromNode, .appendReply s4.term true matchIdx sentAt)]
                timers := timers2
                observes := obs1 ++ obsLog ++ obsCommit ++ obsAck }

      -- Rules 4, 7, 8, 11: AppendReply
      | .appendReply term ok matchIdx sentAt =>
          if term > s.term then
            let (s1, wal1, obs1, timers1) := stepDown s term rand
            { state := s1
              walOps := wal1
              staged := cfg.bug == .voteAmnesia && !wal1.isEmpty
              timers := timers1
              observes := obs1 }
          else if s.role != .leader || term != s.term then
            { state := s }
          else
            let pIdx := fromNode.toNat
            -- Rule 8: update ackSentAt and renew/acquire lease
            let prevAck := s.ackSentAt[pIdx]!
            let newAck := match prevAck with
              | some prev => some (max prev sentAt)
              | none => some sentAt
            let s0 := { s with ackSentAt := s.ackSentAt.set! pIdx newAck }
            let leaseExp' := match computeLeaseBase cfg s0 now with
              | some base =>
                  let cand := base + leaseUs
                  some (match s0.leaseExpiresUs with | some cur => max cur cand | none => cand)
              | none => s0.leaseExpiresUs
            let s1 := { s0 with leaseExpiresUs := leaseExp' }
            if ok then
              let curMatched := s1.matched[pIdx]!
              let newMatched := max curMatched matchIdx
              let newNext := newMatched + 1
              let s2 := {
                s1 with
                matched := s1.matched.set! pIdx newMatched
                nextIdx := s1.nextIdx.set! pIdx newNext
              }
              let newCommit := computeNewCommit cfg s2
              let obsCommit := commitObservations s2.log s2.commit newCommit
              let s3 := { s2 with commit := newCommit }
              let (s4, obsAck) := applyCommitted s3 true
              let sends :=
                if newNext ≤ lastLogIndex s4.log then
                  [(fromNode, buildAppendEntries s4 now fromNode)]
                else
                  []
              { state := s4
                sends
                observes := obsCommit ++ obsAck }
            else
              let curNext := s1.nextIdx[pIdx]!
              let dec := if curNext > 0 then curNext - 1 else 1
              let newNext := max 1 (min dec (matchIdx + 1))
              let s2 := { s1 with nextIdx := s1.nextIdx.set! pIdx newNext }
              let sends :=
                if newNext ≤ lastLogIndex s2.log then
                  [(fromNode, buildAppendEntries s2 now fromNode)]
                else
                  []
              { state := s2, sends }

/-- Pure Raft handler returning `(nextState, List Op)` (RFC-0011). -/
def handle (cfg : Params) (s : NodeState) (now : UInt64) (rand : Nat → Nat) (inp : Input) :
    NodeState × List Op :=
  let out := handleOut cfg s now rand inp
  (out.state, out.toOps)

/-- Adapter connecting `Raft.handle` to `Engine.ProtocolImpl` for the trace emitter. -/
def protocol (bug : RaftBug := .none) : ProtocolImpl NodeState :=
  { initState := {}
    handle := fun ctx s ev =>
      let cfg : Params := { id := ctx.node, nodes := ctx.nodes, bug }
      let (rVal, rng1) := ctx.rng.below tMin
      let rand : Nat → Nat := fun _ => rVal.toNat
      let pickRng (ops : List Op) : Random.NodeRng :=
        if ops.any (fun op => match op with | .setTimer tid _ => tid == timerElection | _ => false)
        then rng1 else ctx.rng
      match ev with
      | .boot =>
          let (rec, openOps) := Wal.prepareOpen 0 ctx.files[0]!.volatile
          let walRecs := rec.records.filterMap decodeWalRecord
          let bootDiskOps := openOps.map (fun wo => match wo with
            | .write f off bytes => Op.write f off bytes
            | .fsync f => Op.fsync f)
          let (s', ops) := handle cfg s ctx.monoUs rand (.boot walRecs)
          (s', pickRng ops, bootDiskOps ++ ops)
      | .message fromNode payload =>
          match decodeMessage payload with
          | some m =>
              let (s', ops) := handle cfg s ctx.monoUs rand (.msg fromNode m)
              (s', pickRng ops, ops)
          | none => (s, ctx.rng, [])
      | .timer tid =>
          let (s', ops) := handle cfg s ctx.monoUs rand (.timer tid)
          (s', pickRng ops, ops)
      | .request id arg =>
          let (s', ops) := handle cfg s ctx.monoUs rand (.request id arg)
          (s', pickRng ops, ops)
    onCrash := fun _ => {} }

-- Codec round-trip guards
#guard decodeWalRecord (encodeWalRecord (.hardState 3 (some 1))) == some (.hardState 3 (some 1))
#guard decodeWalRecord (encodeWalRecord (.hardState 3 none)) == some (.hardState 3 none)
#guard decodeWalRecord (encodeWalRecord (.append 5 { term := 2, id := 9, arg := 42 })) ==
  some (.append 5 { term := 2, id := 9, arg := 42 })
#guard decodeWalRecord (encodeWalRecord (.truncate 4)) == some (.truncate 4)
#guard decodeMessage (encodeMessage (.requestVote 2 10 1)) == some (.requestVote 2 10 1)
#guard decodeMessage (encodeMessage (.voteReply 2 true)) == some (.voteReply 2 true)
#guard decodeMessage (encodeMessage (.appendEntries 2 3 1 2 500 [{ term := 2, id := 7, arg := 8 }])) ==
  some (.appendEntries 2 3 1 2 500 [{ term := 2, id := 7, arg := 8 }])
#guard decodeMessage (encodeMessage (.appendReply 2 true 4 500)) == some (.appendReply 2 true 4 500)

-- Guard 1: Scripted 3-node election and commit
#guard
  let c0 : Params := { id := 0, nodes := 3 }
  let c1 : Params := { id := 1, nodes := 3 }
  let rand : Nat → Nat := fun _ => 0
  -- Boot nodes 0 and 1 at t = 0
  let (s0, _) := handle c0 {} 0 rand (.boot [])
  let (s1, _) := handle c1 {} 0 rand (.boot [])
  -- Node 0 election timeout at t = 200_000 (past T_MIN)
  let (s0, _) := handle c0 s0 200000 rand (.timer timerElection)
  -- Node 1 receives RequestVote(term=1, lastIndex=0, lastTerm=0) at t = 200_000 and grants
  let out1 := handleOut c1 s1 200000 rand (.msg 0 (.requestVote 1 0 0))
  -- Node 0 receives VoteReply(term=1, granted=true) -> wins, appends no-op at index 1
  let out0Win := handleOut c0 s0 201000 rand (.msg 1 (.voteReply 1 true))
  -- Node 0 receives client write request (id=10, arg=16 -> key 0, val 2) -> appends index 2
  let (s0Req, _) := handle c0 out0Win.state 202000 rand (.request 10 16)
  -- Node 1 receives AppendEntries with both entries (no-op + write)
  let out1App := handleOut c1 out1.state 203000 rand
    (.msg 0 (.appendEntries 1 0 0 0 202000 s0Req.log))
  -- Node 0 receives AppendReply(term=1, ok=true, matchIndex=2) -> commits index 2 & applies kv[0]=2
  let out0Com := handleOut c0 s0Req 204000 rand (.msg 1 (.appendReply 1 true 2 202000))
  out1.state.votedFor == some 0
    && out0Win.state.role == .leader
    && out0Win.state.log.length == 1
    && out1App.state.log.length == 2
    && out0Com.state.commit == 2
    && out0Com.state.applied == 2
    && out0Com.state.kv[0]! == 2
    && out0Com.observes.any (fun o => o == obsRequestAcked 10 2)

-- Guard 2: Shorter delayed AppendEntries does NOT truncate existing matching entries
#guard
  let c1 : Params := { id := 1, nodes := 3 }
  let rand : Nat → Nat := fun _ => 0
  let e1 : LogEntry := { term := 1, id := noopId, arg := 0 }
  let e2 : LogEntry := { term := 1, id := 1, arg := 8 }
  let e3 : LogEntry := { term := 1, id := 2, arg := 16 }
  let s1 : NodeState := { term := 1, role := .follower, log := [e1, e2, e3] }
  let out := handleOut c1 s1 300000 rand (.msg 0 (.appendEntries 1 0 0 0 250000 [e1]))
  out.state.log == [e1, e2, e3] && out.walOps == []

-- Guard 3: Raft paper Figure 8 — earlier-term entry on a majority is NOT committed
-- until a current-term entry is replicated on a majority
#guard
  let c0 : Params := { id := 0, nodes := 3 }
  let rand : Nat → Nat := fun _ => 0
  let oldEntry : LogEntry := { term := 1, id := 1, arg := 8 }
  let curEntry : LogEntry := { term := 2, id := noopId, arg := 0 }
  let sLeader : NodeState := {
    term := 2
    role := .leader
    log := [oldEntry, curEntry]
    commit := 0
    applied := 0
    nextIdx := Array.replicate 8 1
    matched := Array.replicate 8 0
  }
  -- Peer 1 acknowledges only index 1 (term 1 < current term 2): must NOT commit index 1
  let outOld := handleOut c0 sLeader 300000 rand (.msg 1 (.appendReply 2 true 1 290000))
  -- Peer 1 acknowledges index 2 (term 2 == current term 2): now commits both 1 and 2
  let outCur := handleOut c0 outOld.state 301000 rand (.msg 1 (.appendReply 2 true 2 295000))
  outOld.state.commit == 0 && outCur.state.commit == 2

-- Guard 4: 3-node Raft runs cleanly under calm profile in Engine with Raft monitors (0 violations)
#guard
  let cfg : Config.Config := { Config.profile .calm .raft with maxEvents := 400 }
  let out := Engine.run (protocol .none) (Monitor.hook .raft) cfg 1 .all
  out.endReason == .budget

-- Guard 5: Leader stepping down on higher-term AppendEntries emits exactly 1 setTimer timerElection,
-- and duplicate RequestVote from already-voted candidate emits no redundant HardState (Rule 14)
#guard
  let c0 : Params := { id := 0, nodes := 3 }
  let rand : Nat → Nat := fun _ => 0
  let sLeader : NodeState := { term := 1, role := .leader }
  let outStep := handleOut c0 sLeader 300000 rand (.msg 1 (.appendEntries 2 0 0 0 290000 []))
  let electionTimers := outStep.timers.filter (fun op =>
    match op with | .setTimer tid _ => tid == timerElection | _ => false)
  let sVoted : NodeState := { term := 2, votedFor := some 1, role := .follower }
  let outDupVote := handleOut c0 sVoted 400000 rand (.msg 1 (.requestVote 2 0 0))
  electionTimers.length == 1 && outDupVote.walOps == []

end Bloodline.Raft
