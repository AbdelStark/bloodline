import Bloodline.Raft.Step

namespace Bloodline.Proofs.Raft

open Bloodline.Engine
open Bloodline.Raft

/-- Local reflexive-transitive closure (no Mathlib dependency). -/
inductive ReflTransGen {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl : ∀ a, ReflTransGen R a a
  | tail : ∀ {a b c}, ReflTransGen R a b → R b c → ReflTransGen R a c

/-- Network message envelope in the Raft transition system. -/
structure Envelope where
  src : NodeId
  dst : NodeId
  msg : Message
  deriving Repr, DecidableEq

/-- Global cluster state for Raft safety proofs (RFC-0011#raft-theorems). -/
structure Cluster where
  nodes   : NodeId → NodeState
  stable  : NodeId → Persistent
  sent    : Envelope → Prop
  elected : UInt32 → NodeId → Prop

/-- Initial cluster state: empty logs, term 0, no votes, no messages, no elections. -/
def Initial (c : Cluster) : Prop :=
  (∀ i, c.nodes i = {})
    ∧ (∀ i, c.stable i = {})
    ∧ (∀ e, ¬ c.sent e)
    ∧ (∀ t i, ¬ c.elected t i)

def updateFn {α : Type} (f : NodeId → α) (i : NodeId) (v : α) : NodeId → α :=
  fun j => if j == i then v else f j

theorem updateFn_self {α : Type} (f : NodeId → α) (i : NodeId) (v : α) :
    updateFn f i v i = v := by
  simp [updateFn]

theorem updateFn_other {α : Type} (f : NodeId → α) {i j : NodeId} (v : α) (h : j ≠ i) :
    updateFn f i v j = f j := by
  simp [updateFn, h]

/-- Post-boot node state reconstructed from durable `Persistent` state. -/
def bootState (p : Persistent) : NodeState :=
  { term := p.term
    votedFor := p.votedFor
    log := p.log
    role := .follower
    lastLeaderContact := some 0 }

/-- Apply a batch of WAL records onto existing durable `Persistent` state. -/
def applyWalRecords (p : Persistent) (recs : List WalRecord) : Persistent :=
  recs.foldl applyWalRecord p

/-- An input is valid for node `i` in cluster `c` if it is a timer, a request,
    or a message previously sent to `i`. (Boots are modeled by `Step.crash`.) -/
def validInput (c : Cluster) (i : NodeId) : Input → Prop
  | .timer _     => True
  | .request _ _ => True
  | .msg src m   => c.sent { src, dst := i, msg := m }
  | .boot _      => False

def addSends (sent : Envelope → Prop) (src : NodeId) (sends : List (NodeId × Message)) :
    Envelope → Prop :=
  fun e => sent e ∨ (e.src = src ∧ (e.dst, e.msg) ∈ sends)

def addElected (elected : UInt32 → NodeId → Prop) (i : NodeId) (s' : NodeState) :
    UInt32 → NodeId → Prop :=
  fun t j => elected t j ∨ (j = i ∧ s'.role = .leader ∧ s'.term = t)

def stepInputCluster (n : UInt8) (bug : RaftBug) (c : Cluster)
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input) : Cluster :=
  let out := handleOut { id := i, nodes := n, bug } (c.nodes i) now rand inp
  let stable' := if out.staged then c.stable i else applyWalRecords (c.stable i) out.walOps
  { nodes   := updateFn c.nodes i out.state
    stable  := updateFn c.stable i stable'
    sent    := addSends c.sent i out.sends
    elected := addElected c.elected i out.state }

def stepPartialCluster (n : UInt8) (bug : RaftBug) (c : Cluster)
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input) (k : Nat) : Cluster :=
  let out := handleOut { id := i, nodes := n, bug } (c.nodes i) now rand inp
  let stable' := if out.staged then c.stable i else applyWalRecords (c.stable i) out.walOps
  { nodes   := updateFn c.nodes i (bootState stable')
    stable  := updateFn c.stable i stable'
    sent    := addSends c.sent i (out.sends.take k)
    elected := addElected c.elected i out.state }

def stepTornCluster (n : UInt8) (bug : RaftBug) (c : Cluster)
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input) (k : Nat) : Cluster :=
  let out := handleOut { id := i, nodes := n, bug } (c.nodes i) now rand inp
  let stable' := applyWalRecords (c.stable i) (out.walOps.take k)
  { c with
    nodes  := updateFn c.nodes i (bootState stable')
    stable := updateFn c.stable i stable' }

/-- Raft cluster transition relation with `input`, `crash`, `partialStep`, and `torn` rules (RFC-0011). -/
inductive Step (n : UInt8) (bug : RaftBug) : Cluster → Cluster → Prop where
  | input {c : Cluster} (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input)
      (hi : i.toNat < n.toNat)
      (hvalid : validInput c i inp) :
      Step n bug c (stepInputCluster n bug c i now rand inp)
  | crash {c : Cluster} (i : NodeId) (hi : i.toNat < n.toNat) :
      Step n bug c {
        c with
        nodes := updateFn c.nodes i (bootState (c.stable i))
      }
  | partialStep {c : Cluster} (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input)
      (k : Nat) (hi : i.toNat < n.toNat) (hvalid : validInput c i inp) :
      Step n bug c (stepPartialCluster n bug c i now rand inp k)
  | torn {c : Cluster} (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input)
      (k : Nat) (hi : i.toNat < n.toNat) (hvalid : validInput c i inp)
      (hk : k < (handleOut { id := i, nodes := n, bug } (c.nodes i) now rand inp).walOps.length) :
      Step n bug c (stepTornCluster n bug c i now rand inp k)

/-- Reachability from any initial cluster state. -/
def Reachable (n : UInt8) (bug : RaftBug) (c : Cluster) : Prop :=
  ∃ c₀, Initial c₀ ∧ ReflTransGen (Step n bug) c₀ c

-- ============================================================================
-- Structural Lemma 1: `handle_shape` (RFC-0011)
-- ============================================================================

def isStageOp : Op → Bool
  | .stage _ _ => true
  | _ => false

def isCommitOp : Op → Bool
  | .commit _ _ => true
  | _ => false

def isSendOp : Op → Bool
  | .send _ _ => true
  | _ => false

/-- Predicate: no `Op.send` appears before an `Op.commit` in `ops`. -/
def noSendBeforeCommit : List Op → Prop
  | [] => True
  | op :: rest =>
      (isSendOp op = true → ∀ op' ∈ rest, isCommitOp op' = false)
        ∧ noSendBeforeCommit rest

/-- When `cfg.bug = .none`, `handleOut` never stages WAL writes. -/
theorem handleOut_not_staged (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (hbug : cfg.bug = .none) :
    (handleOut cfg s now rand inp).staged = false := by
  unfold handleOut
  cases inp with
  | boot _ => rfl
  | timer tid =>
      dsimp only
      repeat (any_goals first | rfl | (simp [hbug]; done) | split)
  | request _ _ =>
      dsimp only
      repeat (any_goals first | rfl | split)
  | msg _ m =>
      cases m with
      | requestVote _ _ _ =>
          dsimp only
          generalize (match s.lastLeaderContact with
            | some t => now - t < tMin
            | none => false) = wc
          repeat (any_goals first | rfl | (simp [hbug]; done) | split)
      | voteReply _ _ =>
          dsimp only
          repeat (any_goals first | rfl | (simp [hbug]; done) | split)
      | appendEntries _ _ _ _ _ _ =>
          dsimp only
          repeat (any_goals first | rfl | (simp [hbug]; done) | split)
      | appendReply _ _ _ _ =>
          dsimp only
          repeat (any_goals first | rfl | (simp [hbug]; done) | split)

private theorem handleOut_timers_no_stage_commit_send (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) :
    ∀ op ∈ (handleOut cfg s now rand inp).timers,
      isStageOp op = false ∧ isCommitOp op = false ∧ isSendOp op = false := by
  have hsd : ∀ (st : NodeState) (t : UInt32),
      ∀ op ∈ (stepDown st t rand).2.2.2,
        isStageOp op = false ∧ isCommitOp op = false ∧ isSendOp op = false := by
    intro st t op hop
    unfold stepDown at hop
    dsimp only at hop
    split at hop
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · simp at hop
  have harm : ∀ (ts : List Op),
      (∀ op ∈ ts, isStageOp op = false ∧ isCommitOp op = false ∧ isSendOp op = false) →
      ∀ op ∈ armElectionOnce ts rand,
        isStageOp op = false ∧ isCommitOp op = false ∧ isSendOp op = false := by
    intro ts hts op hop
    unfold armElectionOnce at hop
    split at hop
    · exact hts op hop
    · simp only [List.mem_append, List.mem_singleton] at hop
      rcases hop with h1 | rfl
      · exact hts op h1
      · exact ⟨rfl, rfl, rfl⟩
  unfold handleOut
  cases inp with
  | boot _ => intro op hop; simp_all [isStageOp, isCommitOp, isSendOp]
  | timer tid =>
      dsimp only
      split
      · split <;> (intro op hop; simp_all [isStageOp, isCommitOp, isSendOp])
      · split
        · split <;> (intro op hop; simp_all [isStageOp, isCommitOp, isSendOp])
        · intro op hop; simp at hop
  | request _ _ =>
      dsimp only
      split
      · intro op hop; simp at hop
      · split
        · split <;> (intro op hop; simp at hop)
        · split <;> (intro op hop; simp at hop)
  | msg _ m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only
          cases s.lastLeaderContact <;> dsimp only <;>
          · split
            · intro op hop; simp at hop
            · split
              · intro op hop; simp at hop
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte]
                  split
                  · exact harm _ (hsd s term)
                  · exact hsd s term
                · simp only [hgt, ↓reduceIte]
                  split
                  · exact harm [] (by intro op hop; simp at hop)
                  · intro op hop; simp at hop
      | voteReply term _ =>
          dsimp only
          split
          · exact hsd s term
          · split
            · intro op hop; simp at hop
            · split
              · intro op hop
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                rcases hop with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
              · intro op hop; simp at hop
      | appendEntries term _ _ _ _ _ =>
          dsimp only
          split
          · intro op hop; simp at hop
          · by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte]
              split <;> exact harm _ (hsd s term)
            · simp only [hgt, ↓reduceIte]
              split <;> exact harm [] (by intro op hop; simp at hop)
      | appendReply term _ _ _ =>
          dsimp only
          split
          · exact hsd s term
          · split
            · intro op hop; simp at hop
            · split <;> (intro op hop; simp at hop)

private theorem noSendBeforeCommit_append {xs ys : List Op}
    (hx : noSendBeforeCommit xs) (hy : noSendBeforeCommit ys)
    (hcross : ∀ op ∈ xs, isSendOp op = true → ∀ op' ∈ ys, isCommitOp op' = false) :
    noSendBeforeCommit (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a t ih =>
      simp only [List.cons_append, noSendBeforeCommit]
      refine ⟨?_, ih hx.2 (fun op hop hsend => hcross op (List.mem_cons_of_mem _ hop) hsend)⟩
      intro hsend op' hop'
      simp only [List.mem_append] at hop'
      rcases hop' with ht | hys
      · exact hx.1 hsend op' ht
      · exact hcross a List.mem_cons_self hsend op' hys

private theorem noSendBeforeCommit_of_no_send {xs : List Op}
    (h : ∀ op ∈ xs, isSendOp op = false) : noSendBeforeCommit xs := by
  induction xs with
  | nil => trivial
  | cons a t ih =>
      refine ⟨?_, ih (fun op hop => h op (List.mem_cons_of_mem _ hop))⟩
      intro hsend
      have hf := h a List.mem_cons_self
      rw [hsend] at hf
      exact Bool.noConfusion hf

private theorem noSendBeforeCommit_of_no_commit {xs : List Op}
    (h : ∀ op ∈ xs, isCommitOp op = false) : noSendBeforeCommit xs := by
  induction xs with
  | nil => trivial
  | cons a t ih =>
      refine ⟨fun _ op' hop' => h op' (List.mem_cons_of_mem _ hop'),
        ih (fun op hop => h op (List.mem_cons_of_mem _ hop))⟩

/-- `handle_shape` (RFC-0011): with `bug = none`, `Raft.handle` emits no `stage`,
    at most one `commit`, and no `send` before any `commit`. -/
theorem handle_shape (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (hbug : cfg.bug = .none) :
    let ops := (Raft.handle cfg s now rand inp).2
    (∀ op ∈ ops, isStageOp op = false)
      ∧ (ops.filter isCommitOp).length ≤ 1
      ∧ noSendBeforeCommit ops := by
  dsimp only [Raft.handle, StepOut.toOps]
  have hns : (handleOut cfg s now rand inp).staged = false :=
    handleOut_not_staged cfg s now rand inp hbug
  have htim := handleOut_timers_no_stage_commit_send cfg s now rand inp
  generalize hout : handleOut cfg s now rand inp = out at hns htim ⊢
  rw [hns]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let obsOps := out.observes.map Op.observe
  let walOp : List Op := if out.walOps.isEmpty then [] else [Op.commit 0 (out.walOps.map encodeWalRecord)]
  let sendOps := out.sends.map (fun p => Op.send p.1 (encodeMessage p.2))
  change (∀ op ∈ obsOps ++ walOp ++ sendOps ++ out.timers, isStageOp op = false)
      ∧ ((obsOps ++ walOp ++ sendOps ++ out.timers).filter isCommitOp).length ≤ 1
      ∧ noSendBeforeCommit (obsOps ++ walOp ++ sendOps ++ out.timers)
  have hobs_all : ∀ op ∈ obsOps, isStageOp op = false ∧ isCommitOp op = false ∧ isSendOp op = false := by
    intro op hop
    simp only [obsOps, List.mem_map] at hop
    obtain ⟨_, _, rfl⟩ := hop
    exact ⟨rfl, rfl, rfl⟩
  have hsend_all : ∀ op ∈ sendOps, isStageOp op = false ∧ isCommitOp op = false := by
    intro op hop
    simp only [sendOps, List.mem_map] at hop
    obtain ⟨_, _, rfl⟩ := hop
    exact ⟨rfl, rfl⟩
  have hwal_stage : ∀ op ∈ walOp, isStageOp op = false := by
    intro op hop
    dsimp [walOp] at hop
    split at hop <;> simp_all [isStageOp]
  have hwal_send : ∀ op ∈ walOp, isSendOp op = false := by
    intro op hop
    dsimp [walOp] at hop
    split at hop <;> simp_all [isSendOp]
  refine ⟨?_, ?_, ?_⟩
  · intro op hop
    simp only [List.mem_append] at hop
    rcases hop with ((h1 | h2) | h3) | h4
    · exact (hobs_all op h1).1
    · exact hwal_stage op h2
    · exact (hsend_all op h3).1
    · exact (htim op h4).1
  · have hf_obs : obsOps.filter isCommitOp = [] :=
      List.filter_eq_nil_iff.mpr (fun op hop => by simp [(hobs_all op hop).2.1])
    have hf_send : sendOps.filter isCommitOp = [] :=
      List.filter_eq_nil_iff.mpr (fun op hop => by simp [(hsend_all op hop).2])
    have hf_tim : out.timers.filter isCommitOp = [] :=
      List.filter_eq_nil_iff.mpr (fun op hop => by simp [(htim op hop).2.1])
    have hf_wal : (walOp.filter isCommitOp).length ≤ 1 := by
      dsimp [walOp]
      split
      · simp
      · simp [List.filter, isCommitOp]
    simp only [List.filter_append, hf_obs, hf_send, hf_tim, List.nil_append, List.append_nil]
    exact hf_wal
  · have hfront : noSendBeforeCommit (obsOps ++ walOp) :=
      noSendBeforeCommit_of_no_send (fun op hop => by
        simp only [List.mem_append] at hop
        rcases hop with h1 | h2
        · exact (hobs_all op h1).2.2
        · exact hwal_send op h2)
    have hback_nc : ∀ op ∈ sendOps ++ out.timers, isCommitOp op = false := by
      intro op hop
      simp only [List.mem_append] at hop
      rcases hop with h1 | h2
      · exact (hsend_all op h1).2
      · exact (htim op h2).2.1
    have hback : noSendBeforeCommit (sendOps ++ out.timers) :=
      noSendBeforeCommit_of_no_commit hback_nc
    have hassoc : obsOps ++ walOp ++ sendOps ++ out.timers = (obsOps ++ walOp) ++ (sendOps ++ out.timers) := by
      simp [List.append_assoc]
    rw [hassoc]
    exact noSendBeforeCommit_append hfront hback (fun _ _ _ op' hop' => hback_nc op' hop')

-- ============================================================================
-- Structural Lemma 2: Term monotonicity & persistence before sending
-- ============================================================================

/-- `applyWalRecords` preserves `term` and `votedFor` when `recs` contains no `HardState`. -/
theorem applyWalRecords_no_hardState (p : Persistent) (recs : List WalRecord)
    (h : ∀ r ∈ recs, ∀ t vf, r ≠ .hardState t vf) :
    (applyWalRecords p recs).term = p.term ∧ (applyWalRecords p recs).votedFor = p.votedFor := by
  unfold applyWalRecords
  induction recs generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
      simp only [List.foldl_cons]
      cases r with
      | hardState t vf => exact absurd rfl (h _ List.mem_cons_self t vf)
      | append idx e =>
          exact ih { p with log := p.log ++ [e] }
            (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
      | truncate f =>
          exact ih { p with log := p.log.take (if f == 0 then 0 else (f - 1).toNat) }
            (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem mergeEntries_no_hardState (log : List LogEntry) (prevIndex : UInt64)
    (incoming : List LogEntry) :
    ∀ r ∈ (Bloodline.Raft.mergeEntries log prevIndex incoming).2.1, ∀ t vf, r ≠ .hardState t vf := by
  unfold Bloodline.Raft.mergeEntries
  suffices H : ∀ (curLog : List LogEntry) (idx : UInt64) (rem : List LogEntry)
      (walRev : List WalRecord) (obsRev : List Observation) (didAppend : Bool),
      (∀ r ∈ walRev, ∀ t vf, r ≠ .hardState t vf) →
      ∀ r ∈ (Bloodline.Raft.mergeEntries.go curLog idx rem walRev obsRev didAppend).2.1,
        ∀ t vf, r ≠ .hardState t vf by
    exact H log (prevIndex + 1) incoming [] [] false (by intro r hr; cases hr)
  intro curLog idx rem
  induction rem generalizing curLog idx with
  | nil =>
      intro walRev obsRev didAppend hw r hr t vf
      simp only [Bloodline.Raft.mergeEntries.go] at hr
      exact hw r (List.mem_reverse.mp hr) t vf
  | cons e rest ih =>
      intro walRev obsRev didAppend hw r hr t vf
      simp only [Bloodline.Raft.mergeEntries.go] at hr
      cases hlog : logAt curLog idx with
      | none =>
          rw [hlog] at hr
          exact ih (curLog ++ [e]) (idx + 1) (WalRecord.append idx e :: walRev) _ true
            (fun r' hr' => by
              cases hr' with
              | head => intro t' vf' hEq; cases hEq
              | tail _ hm => exact hw r' hm)
            r hr t vf
      | some existing =>
          rw [hlog] at hr
          by_cases hterm : (existing.term == e.term) = true
          · simp only [hterm, ↓reduceIte] at hr
            exact ih curLog (idx + 1) walRev obsRev didAppend hw r hr t vf
          · simp only [hterm, Bool.false_eq_true, ↓reduceIte] at hr
            -- Conflict branch: folds `append` onto `truncate idx :: walRev`
            have hfold : ∀ (es : List LogEntry) (l : List LogEntry) (w : List WalRecord) (o : List Observation),
                (∀ r' ∈ w, ∀ t' vf', r' ≠ .hardState t' vf') →
                ∀ r' ∈ (es.foldl (fun (acc : List LogEntry × List WalRecord × List Observation) ent =>
                  let nextIdx := (acc.1.length + 1).toUInt64
                  (acc.1 ++ [ent],
                    WalRecord.append nextIdx ent :: acc.2.1,
                    Bloodline.Monitor.obsEntryAppended ent.term nextIdx (entryDigest ent) :: acc.2.2))
                  (l, w, o)).2.1, ∀ t' vf', r' ≠ .hardState t' vf' := by
              intro es
              induction es with
              | nil => intro l w o hw' r' hr'; exact hw' r' hr'
              | cons e' es' ih2 =>
                  intro l w o hw' r' hr'
                  simp only [List.foldl_cons] at hr'
                  exact ih2 _ _ _ (fun r'' hr'' => by
                    cases hr'' with
                    | head => intro t' vf' hEq; cases hEq
                    | tail _ hm => exact hw' r'' hm) r' hr'
            have hbase : ∀ r' ∈ WalRecord.truncate idx :: walRev, ∀ t' vf', r' ≠ .hardState t' vf' := by
              intro r' hr'
              cases hr' with
              | head => intro t' vf' hEq; cases hEq
              | tail _ hm => exact hw r' hm
            exact hfold (e :: rest) (curLog.take (idx - 1).toNat) (WalRecord.truncate idx :: walRev)
              (Bloodline.Monitor.obsLogTruncated idx :: obsRev) hbase r (List.mem_reverse.mp hr) t vf

private theorem applyCommitted_term_vf (s : NodeState) (isLeader : Bool) :
    (Bloodline.Raft.applyCommitted s isLeader).1.term = s.term ∧
    (Bloodline.Raft.applyCommitted s isLeader).1.votedFor = s.votedFor := by
  unfold Bloodline.Raft.applyCommitted
  suffices H : ∀ (fuel : Nat) (st : NodeState) (obs : List Observation),
      (Bloodline.Raft.applyCommitted.go isLeader st obs fuel).1.term = st.term ∧
      (Bloodline.Raft.applyCommitted.go isLeader st obs fuel).1.votedFor = st.votedFor by
    exact H (s.commit - s.applied).toNat s []
  intro fuel
  induction fuel with
  | zero => intro st obs; exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro st obs
      simp only [Bloodline.Raft.applyCommitted.go]
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · exact ih _ _

/-- Key persistence-before-sending and term-monotonicity lemma on `handleOut`:
    for any non-boot input, `out.state.term ≥ s.term`, every `HardState` in `out.walOps`
    (if any) sits at position 0 with `term ≥ s.term`, and if `p` agrees with `s` on `(term, votedFor)`,
    then `applyWalRecords p out.walOps` agrees with `out.state` on `(term, votedFor)`. -/
theorem handleOut_hardState_and_term (cfg : Params) (s : NodeState) (p : Persistent)
    (now : UInt64) (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hmatch : p.term = s.term ∧ p.votedFor = s.votedFor) :
    let out := handleOut cfg s now rand inp
    s.term ≤ out.state.term
      ∧ (applyWalRecords p out.walOps).term = out.state.term
      ∧ (applyWalRecords p out.walOps).votedFor = out.state.votedFor
      ∧ (∀ k, p.term ≤ (applyWalRecords p (out.walOps.take k)).term) := by
  obtain ⟨ht, hv⟩ := hmatch
  -- Helper when walOps has no HardState and state preserves (term, votedFor)
  have hnohs : ∀ (recs : List WalRecord),
      (∀ r ∈ recs, ∀ t vf, r ≠ .hardState t vf) →
      s.term ≤ s.term
        ∧ (applyWalRecords p recs).term = s.term
        ∧ (applyWalRecords p recs).votedFor = s.votedFor
        ∧ (∀ k, p.term ≤ (applyWalRecords p (recs.take k)).term) := by
    intro recs hnr
    have hall := applyWalRecords_no_hardState p recs hnr
    refine ⟨UInt32.le_refl _, by rw [hall.1, ht], by rw [hall.2, hv], ?_⟩
    intro k
    have htk := applyWalRecords_no_hardState p (recs.take k)
      (fun r hr => hnr r (List.mem_of_mem_take hr))
    rw [htk.1]
    exact UInt32.le_refl _
  -- Helper when walOps = HardState t vf :: tail with t ≥ s.term and tail has no HardState
  have hhs1 : ∀ (t : UInt32) (vf : Option NodeId) (tail : List WalRecord),
      s.term ≤ t →
      (∀ r ∈ tail, ∀ t' vf', r ≠ .hardState t' vf') →
      s.term ≤ t
        ∧ (applyWalRecords p (WalRecord.hardState t vf :: tail)).term = t
        ∧ (applyWalRecords p (WalRecord.hardState t vf :: tail)).votedFor = vf
        ∧ (∀ k, p.term ≤ (applyWalRecords p ((WalRecord.hardState t vf :: tail).take k)).term) := by
    intro t vf tail hle hnt
    have hall := applyWalRecords_no_hardState { p with term := t, votedFor := vf } tail hnt
    refine ⟨hle, ?_, ?_, ?_⟩
    · simp only [applyWalRecords, List.foldl_cons, applyWalRecord] at hall ⊢
      exact hall.1
    · simp only [applyWalRecords, List.foldl_cons, applyWalRecord] at hall ⊢
      exact hall.2
    · intro k
      cases k with
      | zero => exact UInt32.le_refl _
      | succ k' =>
          simp only [List.take_succ_cons, applyWalRecords, List.foldl_cons, applyWalRecord]
          have htk := applyWalRecords_no_hardState { p with term := t, votedFor := vf } (tail.take k')
            (fun r hr => hnt r (List.mem_of_mem_take hr))
          unfold applyWalRecords at htk
          rw [htk.1, ht]
          exact hle
  unfold handleOut
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte]
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte]
          exact hnohs [] (by intro r hr; cases hr)
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          have hltMax : s.term.toNat < 0xFFFFFFFF := by
            have hne : s.term ≠ 0xFFFFFFFF := by
              intro heq; simp [heq] at hskip
            have hlt : s.term.toNat < 2 ^ 32 := s.term.toFin.isLt
            have hneNat : s.term.toNat ≠ 0xFFFFFFFF := by
              intro h; apply hne
              exact UInt32.toNat_inj.mp h
            omega
          have hinc : s.term ≤ s.term + 1 := by
            rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
            have h1 : (1 : UInt32).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by show s.term.toNat + 1 < 2 ^ 32; omega)]
            omega
          exact hhs1 (s.term + 1) (some cfg.id) [] hinc (by intro r hr; cases hr)
      · simp only [hte, Bool.false_eq_true, ↓reduceIte]
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte]
          split <;> exact hnohs [] (by intro r hr; cases hr)
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte]
          exact hnohs [] (by intro r hr; cases hr)
  | request reqId arg =>
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte]
        exact hnohs [] (by intro r hr; cases hr)
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        by_cases hrd : ((arg &&& 1) == 1) = true
        · simp only [hrd, ↓reduceIte]
          split <;> exact hnohs [] (by intro r hr; cases hr)
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
          split
          · exact hnohs [] (by intro r hr; cases hr)
          · exact hnohs _ (by
              intro r hr t' vf' hEq; simp only [List.mem_singleton] at hr; rw [hr] at hEq; cases hEq)
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only
          cases s.lastLeaderContact <;> dsimp only <;>
          · split
            · exact hnohs [] (by intro r hr; cases hr)
            · split
              · exact hnohs [] (by intro r hr; cases hr)
              · rename_i hnotw hnotlt
                have hge : s.term ≤ term := by
                  rw [UInt32.le_iff_toNat_le]
                  have : ¬(term.toNat < s.term.toNat) := by
                    intro h; exact hnotlt (UInt32.lt_iff_toNat_lt.mpr h)
                  omega
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
                  split
                  · have hch : (term != s.term || some fromNode != s.votedFor) = true := by
                      have hne : term ≠ s.term := by
                        intro h; rw [h] at hgt; exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp hgt)
                      simp [hne]
                    simp only [hch, ↓reduceIte]
                    exact hhs1 term (some fromNode) [] hge (by intro r hr; cases hr)
                  · exact hhs1 term none [] hge (by intro r hr; cases hr)
                · simp only [hgt, ↓reduceIte]
                  split
                  · by_cases hch : (s.term != s.term || some fromNode != s.votedFor) = true
                    · simp only [hch, ↓reduceIte]
                      exact hhs1 s.term (some fromNode) [] (UInt32.le_refl _) (by intro r hr; cases hr)
                    · simp only [hch, Bool.false_eq_true, ↓reduceIte]
                      have hvf : some fromNode = s.votedFor := by
                        simp only [bne_self_eq_false, Bool.false_or, bne_iff_ne, ne_eq, Decidable.not_not] at hch
                        exact hch
                      rw [hvf]
                      exact hnohs [] (by intro r hr; cases hr)
                  · exact hnohs [] (by intro r hr; cases hr)
      | voteReply term granted =>
          dsimp only
          split
          · rename_i hgt
            dsimp only [Bloodline.Raft.stepDown]
            exact hhs1 term none [] (UInt32.le_of_lt hgt) (by intro r hr; cases hr)
          · split
            · exact hnohs [] (by intro r hr; cases hr)
            · split
              · exact hnohs _ (by
                  intro r hr t' vf' hEq; simp only [List.mem_singleton] at hr; rw [hr] at hEq; cases hEq)
              · exact hnohs [] (by intro r hr; cases hr)
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          dsimp only
          split
          · exact hnohs [] (by intro r hr; cases hr)
          · rename_i hnotlt
            have hge : s.term ≤ term := by
              rw [UInt32.le_iff_toNat_le]
              have : ¬(term.toNat < s.term.toNat) := by
                intro h; exact hnotlt (UInt32.lt_iff_toNat_lt.mpr h)
              omega
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
              split
              · exact hhs1 term none [] hge (by intro r hr; cases hr)
              · have hm := mergeEntries_no_hardState s.log prevIndex entries
                rw [(applyCommitted_term_vf _ false).1, (applyCommitted_term_vf _ false).2]
                simpa [List.cons_append] using hhs1 term none
                  (Bloodline.Raft.mergeEntries s.log prevIndex entries).2.1 hge hm
            · simp only [hgt, ↓reduceIte]
              split
              · exact hnohs [] (by intro r hr; cases hr)
              · have hm := mergeEntries_no_hardState s.log prevIndex entries
                rw [(applyCommitted_term_vf _ false).1, (applyCommitted_term_vf _ false).2]
                simpa [List.nil_append] using hnohs
                  (Bloodline.Raft.mergeEntries s.log prevIndex entries).2.1 hm
      | appendReply term ok matchIdx sentAt =>
          dsimp only
          split
          · rename_i hgt
            dsimp only [Bloodline.Raft.stepDown]
            exact hhs1 term none [] (UInt32.le_of_lt hgt) (by intro r hr; cases hr)
          · split
            · exact hnohs [] (by intro r hr; cases hr)
            · split
              · rw [(applyCommitted_term_vf _ true).1, (applyCommitted_term_vf _ true).2]
                exact hnohs [] (by intro r hr; cases hr)
              · exact hnohs [] (by intro r hr; cases hr)

/-- Invariant: under `bug = .none`, every node's in-memory `(term, votedFor)` matches its durable `stable`. -/
def StateMatchesStable (c : Cluster) : Prop :=
  ∀ i, (c.stable i).term = (c.nodes i).term ∧ (c.stable i).votedFor = (c.nodes i).votedFor

theorem stateMatchesStable_initial {c : Cluster} (h : Initial c) : StateMatchesStable c := by
  intro i
  rw [h.1 i, h.2.1 i]
  exact ⟨rfl, rfl⟩

theorem stateMatchesStable_step {n : UInt8} {c c' : Cluster}
    (hm : StateMatchesStable c) (hstep : Step n .none c c') :
    StateMatchesStable c' ∧ (∀ i, (c.stable i).term ≤ (c'.stable i).term) := by
  cases hstep with
  | input i now rand inp hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [stepInputCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hcore.2.1, hcore.2.2.1⟩
        · simp only [stepInputCluster, updateFn_other _ _ hj]
          exact hm j
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [stepInputCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte]
          rw [(hm j).1, hcore.2.1]
          exact hcore.1
        · simp only [stepInputCluster, updateFn_other _ _ hj]
          exact Nat.le_refl _
  | crash i hi =>
      refine ⟨?_, fun _ => Nat.le_refl _⟩
      intro j
      by_cases hj : j = i
      · subst hj; simp [updateFn_self, bootState]
      · simp only [updateFn_other _ _ hj]; exact hm j
  | partialStep i now rand inp k hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          simp [stepPartialCluster, updateFn_self, hns, bootState]
        · simp only [stepPartialCluster, updateFn_other _ _ hj]; exact hm j
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [stepPartialCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte]
          rw [(hm j).1, hcore.2.1]
          exact hcore.1
        · simp only [stepPartialCluster, updateFn_other _ _ hj]
          exact Nat.le_refl _
  | torn i now rand inp k hi hvalid hk =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj; simp [stepTornCluster, updateFn_self, bootState]
        · simp only [stepTornCluster, updateFn_other _ _ hj]; exact hm j
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [stepTornCluster, updateFn_self]
          exact hcore.2.2.2 k
        · simp only [stepTornCluster, updateFn_other _ _ hj]
          exact Nat.le_refl _

/-- Every reachable cluster under `bug = .none` satisfies `StateMatchesStable`. -/
theorem reachable_stateMatchesStable {n : UInt8} {c : Cluster} (h : Reachable n .none c) :
    StateMatchesStable c := by
  obtain ⟨c₀, hinit, hsteps⟩ := h
  induction hsteps with
  | refl => exact stateMatchesStable_initial hinit
  | tail _ hstep ih => exact (stateMatchesStable_step ih hstep).1

/-- Stable term monotonicity across multi-step reachable transitions under `bug = .none`. -/
theorem reachable_stable_term_mono {n : UInt8} {c c' : Cluster}
    (hr : Reachable n .none c) (hsteps : ReflTransGen (Step n .none) c c') :
    ∀ i, (c.stable i).term ≤ (c'.stable i).term := by
  induction hsteps with
  | refl => intro _; exact UInt32.le_refl _
  | @tail b _ hprev hstep ih =>
      have hrc : Reachable n .none b := by
        obtain ⟨c₀, hi, h0⟩ := hr
        exact ⟨c₀, hi, by
          clear ih hstep
          induction hprev with
          | refl => exact h0
          | tail _ hs ih2 => exact ReflTransGen.tail ih2 hs⟩
      have hstepMono := (stateMatchesStable_step (reachable_stateMatchesStable hrc) hstep).2
      intro i
      exact UInt32.le_trans (ih i) (hstepMono i)

-- ============================================================================
-- Structural Lemma 3: Majority intersection (over `List.range n`, no Mathlib)
-- ============================================================================

private theorem filter_add_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length + (l.filter q).length ≤
      l.length + (l.filter (fun x => p x && q x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- Any two majorities over `{0, ..., n-1}` share a common node `x < n`. -/
theorem majority_intersection (n : Nat) (p q : Nat → Bool)
    (hp : ((List.range n).filter p).length * 2 > n)
    (hq : ((List.range n).filter q).length * 2 > n) :
    ∃ x, x < n ∧ p x = true ∧ q x = true := by
  have hle := filter_add_le (List.range n) p q
  rw [List.length_range] at hle
  have hpos : 0 < ((List.range n).filter (fun x => p x && q x)).length := by omega
  cases hlist : (List.range n).filter (fun x => p x && q x) with
  | nil => rw [hlist] at hpos; simp at hpos
  | cons x _ =>
      have hmem : x ∈ (List.range n).filter (fun y => p y && q y) := by
        rw [hlist]; exact List.mem_cons_self
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hmem
      exact ⟨x, hmem.1, hmem.2.1, hmem.2.2⟩

-- ============================================================================
-- Non-vacuity examples: every `Step` rule is inhabited (issue #18)
-- ============================================================================

def emptyCluster : Cluster :=
  { nodes := fun _ => {}
    stable := fun _ => {}
    sent := fun _ => False
    elected := fun _ _ => False }

theorem emptyCluster_initial : Initial emptyCluster :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ h => h⟩

example : ∃ c', Step 3 .none emptyCluster c' :=
  ⟨_, Step.input 0 200000 (fun _ => 0) (.timer timerElection) (by decide) trivial⟩

example : ∃ c', Step 3 .none emptyCluster c' :=
  ⟨_, Step.crash 0 (by decide)⟩

example : ∃ c', Step 3 .none emptyCluster c' :=
  ⟨_, Step.partialStep 0 200000 (fun _ => 0) (.timer timerElection) 1 (by decide) trivial⟩

example : ∃ c', Step 3 .none emptyCluster c' :=
  ⟨_, Step.torn 0 200000 (fun _ => 0) (.timer timerElection) 0 (by decide) trivial (by decide)⟩

end Bloodline.Proofs.Raft
