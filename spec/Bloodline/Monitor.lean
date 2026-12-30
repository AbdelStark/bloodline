import Bloodline.Bits
import Bloodline.Log
import Bloodline.Engine

namespace Bloodline.Monitor

open Bloodline.Bits
open Bloodline.Log
open Bloodline.Engine

/-- Observation tag numbers (RFC-0007#observations). -/
inductive ObsTag where
  | leaderElected
  | steppedDown
  | entryAppended
  | logTruncated
  | entryCommitted
  | requestAcked
  | readServed
  | indexIssued
  | statelessSigned
  deriving Repr, DecidableEq

def ObsTag.toUInt8 : ObsTag → UInt8
  | .leaderElected   => 1
  | .steppedDown     => 2
  | .entryAppended   => 3
  | .logTruncated    => 4
  | .entryCommitted  => 5
  | .requestAcked    => 6
  | .readServed      => 7
  | .indexIssued     => 8
  | .statelessSigned => 9

def ObsTag.fromUInt8 : UInt8 → Option ObsTag
  | 1 => some .leaderElected
  | 2 => some .steppedDown
  | 3 => some .entryAppended
  | 4 => some .logTruncated
  | 5 => some .entryCommitted
  | 6 => some .requestAcked
  | 7 => some .readServed
  | 8 => some .indexIssued
  | 9 => some .statelessSigned
  | _ => none

/-- Built-in violation kinds (RFC-0007#built-in-checks). -/
inductive ViolationKind where
  | twoLeaders
  | logMismatch
  | commitDivergence
  | committedEntryLost
  | staleRead
  | orderViolation
  | indexReused
  | malformedObservation
  deriving Repr, DecidableEq

def ViolationKind.toUInt8 : ViolationKind → UInt8
  | .twoLeaders           => 1
  | .logMismatch          => 2
  | .commitDivergence     => 3
  | .committedEntryLost   => 4
  | .staleRead            => 5
  | .orderViolation       => 6
  | .indexReused          => 7
  | .malformedObservation => 15

/-- Which built-in monitors are enabled for a protocol (RFC-0007#interface). -/
inductive MonitorSet where
  | raft  -- V1..V6 + MalformedObservation
  | vein  -- V7 + MalformedObservation
  | none  -- MalformedObservation only (Echo)
  deriving Repr, DecidableEq

/-- Helper constructors for `Engine.Observation` matching RFC-0007 encoding. -/
def obsLeaderElected (term : UInt32) : Observation :=
  { tag := ObsTag.leaderElected.toUInt8, aux := term, a := 0, b := 0 }

def obsSteppedDown (term : UInt32) : Observation :=
  { tag := ObsTag.steppedDown.toUInt8, aux := term, a := 0, b := 0 }

def obsEntryAppended (term : UInt32) (index digest : UInt64) : Observation :=
  { tag := ObsTag.entryAppended.toUInt8, aux := term, a := index, b := digest }

def obsLogTruncated (fromIdx : UInt64) : Observation :=
  { tag := ObsTag.logTruncated.toUInt8, aux := 0, a := fromIdx, b := 0 }

def obsEntryCommitted (term : UInt32) (index digest : UInt64) : Observation :=
  { tag := ObsTag.entryCommitted.toUInt8, aux := term, a := index, b := digest }

def obsRequestAcked (reqId : UInt32) (index : UInt64) : Observation :=
  { tag := ObsTag.requestAcked.toUInt8, aux := reqId, a := index, b := 0 }

def obsReadServed (reqId : UInt32) (applied : UInt64) : Observation :=
  { tag := ObsTag.readServed.toUInt8, aux := reqId, a := applied, b := 0 }

def obsIndexIssued (reqId : UInt32) (index : UInt64) : Observation :=
  { tag := ObsTag.indexIssued.toUInt8, aux := reqId, a := index, b := 0 }

def obsStatelessSigned (reqId : UInt32) : Observation :=
  { tag := ObsTag.statelessSigned.toUInt8, aux := reqId, a := 0, b := 0 }

/-- Rolling FNV-1a shadow-log prefix hash (RFC-0007#state-and-algorithms). -/
def prefixHash (prev : UInt64) (term : UInt32) (digest : UInt64) : UInt64 :=
  fnv1a (encodeU64LE prev ++ encodeU32LE term ++ encodeU64LE digest)

structure ShadowEntry where
  term       : UInt32
  digest     : UInt64
  prefixHash : UInt64
  deriving Repr, DecidableEq, Inhabited

structure CommittedEntry where
  term       : UInt32
  digest     : UInt64
  prefixHash : UInt64
  commitTerm : UInt32
  deriving Repr, DecidableEq, Inhabited

structure NodeView where
  shadowLog  : Array ShadowEntry := #[]
  leaderTerm : Option UInt32 := none
  deriving Repr, DecidableEq, Inhabited

structure MonitorState where
  set           : MonitorSet
  nodes         : Array NodeView := Array.replicate 8 {}
  electedByTerm : List (UInt32 × UInt8) := []
  seenPrefixes  : List ((UInt64 × UInt32) × UInt64) := []
  committed     : Array CommittedEntry := #[]
  highestAcked  : UInt64 := 0
  requestMinAck : List (UInt32 × UInt64) := []
  issuedIndices : List (UInt8 × UInt64) := []
  deriving Repr

private def lookupAssoc [BEq κ] : List (κ × ν) → κ → Option ν
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else lookupAssoc rest key

private def updateNode (st : MonitorState) (node : UInt8) (f : NodeView → NodeView) : MonitorState :=
  let idx := node.toNat
  if idx < st.nodes.size then
    { st with nodes := st.nodes.set! idx (f st.nodes[idx]!) }
  else
    st

private def highestCommittedBelow (committed : Array CommittedEntry) (t : UInt32) : Nat :=
  let rec go (idx : Nat) (best : Nat) : Nat :=
    if _h : idx ≥ committed.size then
      best
    else
      let e := committed[idx]!
      let nextBest := if e.commitTerm < t then idx + 1 else best
      go (idx + 1) nextBest
  termination_by committed.size - idx
  go 0 0

private def firstDiffIndex (shadow : Array ShadowEntry) (committed : Array CommittedEntry)
    (hi : Nat) : Option (Nat × UInt64) :=
  let rec go (idx : Nat) : Option (Nat × UInt64) :=
    if _h : idx ≥ hi then
      none
    else
      let ce := committed[idx]!
      match shadow[idx]? with
      | some se =>
          if se.prefixHash == ce.prefixHash then go (idx + 1)
          else some (idx + 1, ce.digest)
      | none => some (idx + 1, ce.digest)
  termination_by hi - idx
  go 0

private def mkViol (timeUs : UInt64) (node : UInt8) (kind : ViolationKind)
    (aux : UInt32) (a b : UInt64) : Log.Record :=
  mkViolation timeUs node kind.toUInt8 aux a b

/-- Process one event-log record and return updated state plus optional `Violation` record. -/
def step (st : MonitorState) (r : Log.Record) : MonitorState × Option Log.Record :=
  match r.kind with
  | .boot =>
      (updateNode st r.node (fun _ => { shadowLog := #[], leaderTerm := none }), none)
  | .crash =>
      (updateNode st r.node (fun nv => { nv with leaderTerm := none }), none)
  | .request =>
      let reqId := r.a.toUInt32
      match lookupAssoc st.requestMinAck reqId with
      | some _ => (st, none)
      | none => ({ st with requestMinAck := (reqId, st.highestAcked) :: st.requestMinAck }, none)
  | .observe =>
      let node := r.node
      let nv := st.nodes[node.toNat]!
      match ObsTag.fromUInt8 r.tag with
      | none =>
          (st, some (mkViol r.timeUs node .malformedObservation r.aux r.a r.tag.toUInt64))

      | some .leaderElected =>
          let t := r.aux
          let st1 := updateNode st node (fun v => { v with leaderTerm := some t })
          if st1.set != .raft then
            (st1, none)
          else
            match lookupAssoc st1.electedByTerm t with
            | some other =>
                if other != node then
                  (st1, some (mkViol r.timeUs node .twoLeaders t 0 other.toUInt64))
                else
                  let hi := highestCommittedBelow st1.committed t
                  if hi == 0 then (st1, none)
                  else
                    let shadow := st1.nodes[node.toNat]!.shadowLog
                    match firstDiffIndex shadow st1.committed hi with
                    | some (k, expDigest) =>
                        (st1, some (mkViol r.timeUs node .committedEntryLost t k.toUInt64 expDigest))
                    | none => (st1, none)
            | none =>
                let st2 := { st1 with electedByTerm := (t, node) :: st1.electedByTerm }
                let hi := highestCommittedBelow st2.committed t
                if hi == 0 then (st2, none)
                else
                  let shadow := st2.nodes[node.toNat]!.shadowLog
                  match firstDiffIndex shadow st2.committed hi with
                  | some (k, expDigest) =>
                      (st2, some (mkViol r.timeUs node .committedEntryLost t k.toUInt64 expDigest))
                  | none => (st2, none)

      | some .steppedDown =>
          (updateNode st node (fun v => { v with leaderTerm := none }), none)

      | some .entryAppended =>
          let term := r.aux
          let index := r.a
          let digest := r.b
          let expected := nv.shadowLog.size.toUInt64 + 1
          if index != expected then
            (st, some (mkViol r.timeUs node .malformedObservation term index expected))
          else
            let prevPref :=
              if nv.shadowLog.isEmpty then 0
              else nv.shadowLog[nv.shadowLog.size - 1]!.prefixHash
            let pref := prefixHash prevPref term digest
            let entry : ShadowEntry := { term, digest, prefixHash := pref }
            let st1 := updateNode st node (fun v => { v with shadowLog := v.shadowLog.push entry })
            if st1.set != .raft then
              (st1, none)
            else
              match lookupAssoc st1.seenPrefixes (index, term) with
              | some firstPref =>
                  if firstPref != pref then
                    (st1, some (mkViol r.timeUs node .logMismatch term index firstPref))
                  else
                    (st1, none)
              | none =>
                  ({ st1 with seenPrefixes := ((index, term), pref) :: st1.seenPrefixes }, none)

      | some .logTruncated =>
          let fromIdx := r.a
          let maxFrom := nv.shadowLog.size.toUInt64 + 1
          if fromIdx < 1 || fromIdx > maxFrom then
            (st, some (mkViol r.timeUs node .malformedObservation 0 fromIdx maxFrom))
          else
            let keep := (fromIdx - 1).toNat
            let st1 := updateNode st node (fun v => { v with shadowLog := v.shadowLog.extract 0 keep })
            (st1, none)

      | some .entryCommitted =>
          let term := r.aux
          let index := r.a
          let digest := r.b
          if index < 1 then
            (st, some (mkViol r.timeUs node .malformedObservation term index 1))
          else if index.toNat ≤ st.committed.size then
            if st.set != .raft then
              (st, none)
            else
              let existing := st.committed[index.toNat - 1]!
              if existing.term != term || existing.digest != digest then
                (st, some (mkViol r.timeUs node .commitDivergence term index existing.digest))
              else
                (st, none)
          else
            let expected := st.committed.size.toUInt64 + 1
            if index != expected then
              (st, some (mkViol r.timeUs node .malformedObservation term index expected))
            else
              match nv.leaderTerm with
              | none =>
                  -- OBS-4: first EntryCommitted for an index must come from a current leader
                  (st, some (mkViol r.timeUs node .malformedObservation term index 0))
              | some cTerm =>
                  let prevPref :=
                    if st.committed.isEmpty then 0
                    else st.committed[st.committed.size - 1]!.prefixHash
                  let pref := prefixHash prevPref term digest
                  let ce : CommittedEntry := { term, digest, prefixHash := pref, commitTerm := cTerm }
                  ({ st with committed := st.committed.push ce }, none)

      | some .requestAcked =>
          let reqId := r.aux
          let index := r.a
          match lookupAssoc st.requestMinAck reqId with
          | none =>
              (st, some (mkViol r.timeUs node .malformedObservation reqId index 0))
          | some minBefore =>
              if index < 1 || index.toNat > st.committed.size then
                (st, some (mkViol r.timeUs node .malformedObservation reqId index st.committed.size.toUInt64))
              else if st.set == .raft && index ≤ minBefore then
                (st, some (mkViol r.timeUs node .orderViolation reqId index minBefore))
              else
                ({ st with highestAcked := max st.highestAcked index }, none)

      | some .readServed =>
          let reqId := r.aux
          let applied := r.a
          if st.set == .raft && applied < st.highestAcked then
            (st, some (mkViol r.timeUs node .staleRead reqId applied st.highestAcked))
          else
            (st, none)

      | some .indexIssued =>
          let reqId := r.aux
          let index := r.a
          if st.set != .vein then
            (st, none)
          else if st.issuedIndices.elem (node, index) then
            (st, some (mkViol r.timeUs node .indexReused reqId index index))
          else
            ({ st with issuedIndices := (node, index) :: st.issuedIndices }, none)

      | some .statelessSigned =>
          (st, none)

  | _ => (st, none)

/-- Build an `Engine.MonitorHook` for the given `MonitorSet`. -/
def hook (set : MonitorSet) : MonitorHook MonitorState :=
  { init := { set }
    onRecord := step }

/-- Run a sequence of records through a monitor, returning the first violation `(kind, a)` (if any). -/
def checkSequenceFull (set : MonitorSet) (recs : List Log.Record) : Option (UInt8 × UInt64) :=
  let rec go (st : MonitorState) : List Log.Record → Option (UInt8 × UInt64)
    | [] => none
    | r :: rest =>
        let (st', viol?) := step st r
        match viol? with
        | some vr => some (vr.tag, vr.a)
        | none => go st' rest
  go { set } recs

/-- Run a sequence of records through a monitor, returning the first violation kind (if any). -/
def checkSequence (set : MonitorSet) (recs : List Log.Record) : Option UInt8 :=
  (checkSequenceFull set recs).map Prod.fst

-- Shared test sequences matching `conformance/fixtures/monitor_cases.tsv`
-- V1: TwoLeaders (trigger + near-miss)
#guard checkSequence .raft [
    mkObserve 1 0 1 1 0 0,
    mkObserve 2 1 1 1 0 0
  ] == some ViolationKind.twoLeaders.toUInt8

#guard checkSequence .raft [
    mkObserve 1 0 1 1 0 0,
    mkObserve 2 1 1 2 0 0
  ] == none

-- V2: LogMismatch (trigger: indices 1 & 2 have distinct terms, fires specifically at (index=3, term=3) via rolling prefix hash; near-miss: identical prefix)
#guard checkSequenceFull .raft [
    mkObserve 1 0 3 1 1 100,
    mkObserve 2 0 3 1 2 200,
    mkObserve 3 0 3 3 3 300,
    mkObserve 4 1 3 2 1 999,
    mkObserve 5 1 3 2 2 200,
    mkObserve 6 1 3 3 3 300
  ] == some (ViolationKind.logMismatch.toUInt8, 3)

#guard checkSequence .raft [
    mkObserve 1 0 3 1 1 100,
    mkObserve 2 0 3 1 2 200,
    mkObserve 3 0 3 2 3 300,
    mkObserve 4 1 3 1 1 100,
    mkObserve 5 1 3 1 2 200,
    mkObserve 6 1 3 2 3 300
  ] == none

-- V3: CommitDivergence (trigger + near-miss)
#guard checkSequence .raft [
    mkObserve 1 0 1 1 0 0,
    mkObserve 2 0 5 1 1 111,
    mkObserve 3 1 5 1 1 222
  ] == some ViolationKind.commitDivergence.toUInt8

#guard checkSequence .raft [
    mkObserve 1 0 1 1 0 0,
    mkObserve 2 0 5 1 1 111,
    mkObserve 3 1 5 1 1 111
  ] == none

-- V4: CommittedEntryLost (trigger: higher-term leader lacks entry; near-miss: late lower-term leader lacks higher-term commit)
#guard checkSequence .raft [
    mkObserve 1 0 1 1 0 0,
    mkObserve 2 0 3 1 1 111,
    mkObserve 3 0 5 1 1 111,
    mkObserve 4 1 1 2 0 0
  ] == some ViolationKind.committedEntryLost.toUInt8

#guard checkSequence .raft [
    mkObserve 1 0 1 3 0 0,
    mkObserve 2 0 3 3 1 111,
    mkObserve 3 0 5 3 1 111,
    mkObserve 4 1 1 2 0 0
  ] == none

-- V5: StaleRead (trigger: applied < highestAcked; near-miss: applied == highestAcked)
#guard checkSequence .raft [
    mkRequest 1 0 10 42,
    mkObserve 2 0 1 1 0 0,
    mkObserve 3 0 3 1 1 111,
    mkObserve 4 0 5 1 1 111,
    mkObserve 5 0 6 10 1 0,
    mkObserve 6 0 7 11 0 0
  ] == some ViolationKind.staleRead.toUInt8

#guard checkSequence .raft [
    mkRequest 1 0 10 42,
    mkObserve 2 0 1 1 0 0,
    mkObserve 3 0 3 1 1 111,
    mkObserve 4 0 5 1 1 111,
    mkObserve 5 0 6 10 1 0,
    mkObserve 6 0 7 11 1 0
  ] == none

-- V6: OrderViolation (trigger: req 11 issued after req 10 acked at 2, then req 11 acked at 2; near-miss: acked at 3)
#guard checkSequence .raft [
    mkRequest 1 0 10 1,
    mkObserve 2 0 1 1 0 0,
    mkObserve 3 0 3 1 1 111,
    mkObserve 4 0 3 1 2 222,
    mkObserve 5 0 5 1 1 111,
    mkObserve 6 0 5 1 2 222,
    mkObserve 7 0 6 10 2 0,
    mkRequest 8 0 11 2,
    mkObserve 9 0 6 11 2 0
  ] == some ViolationKind.orderViolation.toUInt8

#guard checkSequence .raft [
    mkRequest 1 0 10 1,
    mkObserve 2 0 1 1 0 0,
    mkObserve 3 0 3 1 1 111,
    mkObserve 4 0 3 1 2 222,
    mkObserve 5 0 3 1 3 333,
    mkObserve 6 0 5 1 1 111,
    mkObserve 7 0 5 1 2 222,
    mkObserve 8 0 5 1 3 333,
    mkObserve 9 0 6 10 2 0,
    mkRequest 10 0 11 2,
    mkObserve 11 0 6 11 3 0
  ] == none

-- V7: IndexReused (trigger + near-miss)
#guard checkSequence .vein [
    mkObserve 1 0 8 1 0 0,
    mkObserve 2 0 8 2 0 0
  ] == some ViolationKind.indexReused.toUInt8

#guard checkSequence .vein [
    mkObserve 1 0 8 1 0 0,
    mkObserve 2 0 8 2 1 0
  ] == none

-- V15: MalformedObservation (trigger: gap in EntryAppended index 2 without 1; near-miss: contiguous 1 then Boot reset then 1)
#guard checkSequence .none [
    mkObserve 1 0 3 1 2 100
  ] == some ViolationKind.malformedObservation.toUInt8

#guard checkSequence .none [
    mkObserve 1 0 3 1 1 100,
    mkBoot    2 0 1,
    mkObserve 3 0 3 1 1 100
  ] == none

end Bloodline.Monitor
