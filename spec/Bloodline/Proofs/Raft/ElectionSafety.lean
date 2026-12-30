import Bloodline.Proofs.Raft.System

namespace Bloodline.Proofs.Raft

open Bloodline.Engine
open Bloodline.Raft

-- ============================================================================
-- Bitmask and popcount helpers for `votes : UInt8` (up to 8 nodes, RFC-0003)
-- ============================================================================

def bitSet (mask : UInt8) (b : UInt8) : Bool :=
  ((mask >>> b) &&& 1) != 0

private theorem bitSet_eq_testBit (mask : UInt8) (b : Nat) (hb : b < 8) :
    bitSet mask b.toUInt8 = mask.toNat.testBit b := by
  unfold bitSet
  have hbmod : b % 256 = b := Nat.mod_eq_of_lt (by omega)
  have hbmod8 : b % 8 = b := Nat.mod_eq_of_lt hb
  have hbn : b.toUInt8.toNat = b := by
    simp [UInt8.toNat_ofNat', hbmod]
  have hsr : (mask >>> b.toUInt8).toNat = mask.toNat >>> b := by
    rw [UInt8.toNat_shiftRight, hbn, hbmod8]
  have hand : ((mask >>> b.toUInt8) &&& 1).toNat = (mask.toNat >>> b) &&& 1 := by
    rw [UInt8.toNat_and, hsr]
    rfl
  have htb : mask.toNat.testBit b = (((mask.toNat >>> b) &&& 1) != 0) := by
    rw [Nat.testBit, Nat.and_one_is_mod]
    cases h : (mask.toNat >>> b) % 2 with
    | zero => simp [h]
    | succ k =>
        have hlt : (mask.toNat >>> b) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : k = 0 := by omega
        subst this
        simp [h]
  rw [htb]
  have hne : (((mask >>> b.toUInt8) &&& 1) != 0) = ((((mask >>> b.toUInt8) &&& 1).toNat) != 0) := by
    cases h : ((mask >>> b.toUInt8) &&& 1) == 0 with
    | true =>
        have h0 : ((mask >>> b.toUInt8) &&& 1) = 0 := eq_of_beq h
        simp [h0]
    | false =>
        have hne0 : ((mask >>> b.toUInt8) &&& 1) ≠ 0 := by
          intro heq; rw [heq] at h; simp at h
        have hnat : ((mask >>> b.toUInt8) &&& 1).toNat ≠ 0 := by
          intro heq; apply hne0; exact UInt8.toNat_inj.mp heq
        have hbeq : (((mask >>> b.toUInt8) &&& 1).toNat == 0) = false := beq_false_of_ne hnat
        simp only [bne, h, hbeq]
  rw [hne, hand]

private theorem bitSet_zero (b : Nat) (hb : b < 8) :
    bitSet 0 b.toUInt8 = false := by
  rw [bitSet_eq_testBit 0 b hb]
  simp

private theorem bitSet_setBit8 (mask : UInt8) (v : NodeId) (hv : v.toNat < 8)
    (b : Nat) (hb : b < 8) :
    bitSet (setBit8 mask v) b.toUInt8 = true ↔
      bitSet mask b.toUInt8 = true ∨ b = v.toNat := by
  rw [bitSet_eq_testBit _ b hb, bitSet_eq_testBit _ b hb]
  unfold setBit8
  rw [UInt8.toNat_or, Nat.testBit_or, Bool.or_eq_true]
  have hvmod8 : v.toNat % 8 = v.toNat := Nat.mod_eq_of_lt hv
  have hsl : ((1 : UInt8) <<< v).toNat = (1 <<< v.toNat) % 256 := by
    rw [UInt8.toNat_shiftLeft, hvmod8]
    rfl
  have hlt256 : 1 <<< v.toNat < 256 := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ v.toNat < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hv
    omega
  rw [hsl, Nat.mod_eq_of_lt hlt256, Nat.testBit_shiftLeft]
  have h1 : (1 : Nat).testBit (b - v.toNat) = decide (b - v.toNat = 0) := by
    cases h : b - v.toNat with
    | zero => decide
    | succ k =>
        have hdiv : 1 >>> (k + 1) = 0 := by
          rw [Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
          have hle : 1 / 2 ^ k ≤ 1 := Nat.div_le_self 1 _
          exact Nat.div_eq_of_lt (by omega)
        simp [Nat.testBit, hdiv]
  rw [h1]
  by_cases hge : v.toNat ≤ b
  · have hd : decide (b ≥ v.toNat) = true := decide_eq_true hge
    simp only [hd, Bool.true_and]
    constructor
    · rintro (h | hsub)
      · exact Or.inl h
      · right
        have h0 : b - v.toNat = 0 := of_decide_eq_true hsub
        omega
    · rintro (h | rfl)
      · exact Or.inl h
      · right; simp
  · have hd : decide (b ≥ v.toNat) = false := decide_eq_false hge
    simp only [hd, Bool.false_and, Bool.false_eq_true, or_false]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact absurd (Nat.le_refl _) hge

private theorem foldl_count_eq {α : Type} (l : List α) (p : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init = init + (l.filter p).length := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases hp : p a <;> simp [ih] <;> omega

private theorem popcount8_eq_filter_length (mask : UInt8) :
    popcount8 mask = ((List.range 8).filter (fun b => bitSet mask b.toUInt8)).length := by
  unfold popcount8 bitSet
  have h := foldl_count_eq (List.range 8) (fun b => ((mask >>> b.toUInt8) &&& 1) != 0) 0
  omega

private theorem range_split_le (n m : Nat) (h : n ≤ m) :
    List.range m = List.range n ++ (List.range (m - n)).map (· + n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub : n + k - n = k := by omega
  rw [hsub]
  clear h hsub
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]
      simp [Nat.add_comm]

private theorem popcount8_eq_range_n (n : UInt8) (hn : n.toNat ≤ 8) (mask : UInt8)
    (hbound : ∀ b : Nat, b < 8 → bitSet mask b.toUInt8 = true → b < n.toNat) :
    popcount8 mask = ((List.range n.toNat).filter (fun b => bitSet mask b.toUInt8)).length := by
  rw [popcount8_eq_filter_length, range_split_le n.toNat 8 hn, List.filter_append, List.length_append]
  have htail : ((List.range (8 - n.toNat)).map (· + n.toNat)).filter (fun b => bitSet mask b.toUInt8) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_range] at hy
    cases h : bitSet mask (y + n.toNat).toUInt8 with
    | false => simp
    | true =>
        have hlt := hbound (y + n.toNat) (by omega) h
        omega
  rw [htail]
  simp

-- ============================================================================
-- Handler structural lemmas for election safety
-- ============================================================================

/-- For any non-boot input, if applying a prefix `k` of `out.walOps` keeps `term` equal to `p.term`
    and `p.votedFor = some c₁`, then `votedFor` remains `some c₁`. -/
private theorem handleOut_same_term_preserves_vote (cfg : Params) (s : NodeState) (p : Persistent)
    (now : UInt64) (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hmatch : p.term = s.term ∧ p.votedFor = s.votedFor)
    (c₁ : NodeId) (hv : p.votedFor = some c₁) (k : Nat) :
    let out := handleOut cfg s now rand inp
    (applyWalRecords p (out.walOps.take k)).term = p.term →
    (applyWalRecords p (out.walOps.take k)).votedFor = some c₁ := by
  obtain ⟨ht, hvf⟩ := hmatch
  have hsv : s.votedFor = some c₁ := hvf.symm.trans hv
  -- Helper when walOps has no HardState
  have hnohs : ∀ (recs : List WalRecord),
      (∀ r ∈ recs, ∀ t vf, r ≠ .hardState t vf) →
      (applyWalRecords p (recs.take k)).term = p.term →
      (applyWalRecords p (recs.take k)).votedFor = some c₁ := by
    intro recs hnr _
    have htk := applyWalRecords_no_hardState p (recs.take k)
      (fun r hr => hnr r (List.mem_of_mem_take hr))
    rw [htk.2, hv]
  -- Helper when walOps = HardState t vf :: tail with t > p.term and tail has no HardState
  have hgt_hs : ∀ (t : UInt32) (vf : Option NodeId) (tail : List WalRecord),
      p.term < t →
      (∀ r ∈ tail, ∀ t' vf', r ≠ .hardState t' vf') →
      (applyWalRecords p ((WalRecord.hardState t vf :: tail).take k)).term = p.term →
      (applyWalRecords p ((WalRecord.hardState t vf :: tail).take k)).votedFor = some c₁ := by
    intro t vf tail hlt hnt heq
    cases k with
    | zero => simpa [applyWalRecords] using hv
    | succ k' =>
        simp only [List.take_succ_cons, applyWalRecords, List.foldl_cons, applyWalRecord] at heq ⊢
        have htk := applyWalRecords_no_hardState { p with term := t, votedFor := vf } (tail.take k')
          (fun r hr => hnt r (List.mem_of_mem_take hr))
        unfold applyWalRecords at htk
        rw [htk.1] at heq
        dsimp only at heq
        rw [heq] at hlt
        exact absurd (UInt32.lt_iff_toNat_lt.mp hlt) (Nat.lt_irrefl _)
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
              intro h; apply hne; exact UInt32.toNat_inj.mp h
            omega
          have hlt : p.term < s.term + 1 := by
            rw [ht, UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
            have h1 : (1 : UInt32).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by show s.term.toNat + 1 < 2 ^ 32; omega)]
            omega
          exact hgt_hs (s.term + 1) (some cfg.id) [] hlt (by intro r hr; cases hr)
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
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
                  have hlt : p.term < term := by rw [ht]; exact hgt
                  split
                  · have hch : (term != s.term || some fromNode != s.votedFor) = true := by
                      have hne : term ≠ s.term := by
                        intro h; rw [h] at hgt; exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp hgt)
                      simp [hne]
                    simp only [hch, ↓reduceIte]
                    exact hgt_hs term (some fromNode) [] hlt (by intro r hr; cases hr)
                  · exact hgt_hs term none [] hlt (by intro r hr; cases hr)
                · simp only [hgt, ↓reduceIte]
                  split
                  · rename_i hcan
                    have hvfEq : some fromNode = some c₁ := by
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcan
                      rcases hcan.1 with hnone | hsame
                      · rw [hsv] at hnone; cases hnone
                      · rw [hsv] at hsame; exact hsame.symm
                    have hch : (s.term != s.term || some fromNode != s.votedFor) = false := by
                      simp [hsv, hvfEq]
                    simp only [hch, Bool.false_eq_true, ↓reduceIte]
                    exact hnohs [] (by intro r hr; cases hr)
                  · exact hnohs [] (by intro r hr; cases hr)
      | voteReply term granted =>
          dsimp only
          split
          · rename_i hgt
            dsimp only [Bloodline.Raft.stepDown]
            have hlt : p.term < term := by rw [ht]; exact hgt
            exact hgt_hs term none [] hlt (by intro r hr; cases hr)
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
          · by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
              have hlt : p.term < term := by rw [ht]; exact hgt
              split
              · exact hgt_hs term none [] hlt (by intro r hr; cases hr)
              · have hm := mergeEntries_no_hardState s.log prevIndex entries
                simpa [List.cons_append] using hgt_hs term none
                  (Bloodline.Raft.mergeEntries s.log prevIndex entries).2.1 hlt hm
            · simp only [hgt, ↓reduceIte]
              split
              · exact hnohs [] (by intro r hr; cases hr)
              · have hm := mergeEntries_no_hardState s.log prevIndex entries
                simpa [List.nil_append] using hnohs
                  (Bloodline.Raft.mergeEntries s.log prevIndex entries).2.1 hm
      | appendReply term ok matchIdx sentAt =>
          dsimp only
          split
          · rename_i hgt
            dsimp only [Bloodline.Raft.stepDown]
            have hlt : p.term < term := by rw [ht]; exact hgt
            exact hgt_hs term none [] hlt (by intro r hr; cases hr)
          · split
            · exact hnohs [] (by intro r hr; cases hr)
            · split <;> exact hnohs [] (by intro r hr; cases hr)

private theorem not_mem_ite_buildAppendEntries {p : Prop} [Decidable p]
    (cand fromNode : NodeId) (t : UInt32) (st : NodeState) (now : UInt64) :
    (cand, Message.voteReply t true) ∉
      (if p then [(fromNode, buildAppendEntries st now fromNode)] else []) := by
  by_cases hp : p <;> simp [hp, buildAppendEntries]

/-- Whenever `handleOut` emits `(cand, .voteReply t true)` in `sends`, the output state has
    `term = t` and `votedFor = some cand`. -/
private theorem handleOut_send_voteReply_true (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (cand : NodeId) (t : UInt32)
    (hmem : (cand, Message.voteReply t true) ∈ (handleOut cfg s now rand inp).sends) :
    (handleOut cfg s now rand inp).state.term = t
      ∧ (handleOut cfg s now rand inp).state.votedFor = some cand := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem ⊢
      split at hmem
      · split at hmem
        · simp at hmem
        · simp only [List.mem_map] at hmem
          obtain ⟨_, _, heq⟩ := hmem
          cases heq
      · split at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem
            obtain ⟨_, _, heq⟩ := hmem
            unfold Bloodline.Raft.buildAppendEntries at heq
            cases heq
        · simp at hmem
  | request _ _ =>
      dsimp only at hmem ⊢
      split at hmem
      · simp at hmem
      · split at hmem
        · split at hmem <;> simp at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem
            obtain ⟨_, _, heq⟩ := hmem
            unfold Bloodline.Raft.buildAppendEntries at heq
            cases heq
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only at hmem ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem ⊢ <;>
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp at hmem
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem ⊢
                  split at hmem
                  · simp only [List.mem_singleton, Prod.mk.injEq, Message.voteReply.injEq] at hmem
                    obtain ⟨rfl, rfl, _⟩ := hmem
                    simp only [*, ↓reduceIte]
                    exact ⟨rfl, rfl⟩
                  · simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem ⊢
                  split at hmem
                  · simp only [List.mem_singleton, Prod.mk.injEq, Message.voteReply.injEq] at hmem
                    obtain ⟨rfl, rfl, _⟩ := hmem
                    simp only [*, ↓reduceIte]
                    exact ⟨rfl, rfl⟩
                  · simp at hmem
      | voteReply term granted =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp only [List.mem_map] at hmem
                obtain ⟨_, _, heq⟩ := hmem
                unfold Bloodline.Raft.buildAppendEntries at heq
                cases heq
              · simp at hmem
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem ⊢
              split at hmem <;> simp at hmem
            · simp only [hgt, ↓reduceIte] at hmem ⊢
              split at hmem <;> simp at hmem
      | appendReply term ok matchIdx sentAt =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem <;>
              exact absurd hmem (not_mem_ite_buildAppendEntries _ _ _ _ _)

/-- `applyCommitted` preserves `role` and `votes`. -/
private theorem applyCommitted_role_votes (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.role = s.role
      ∧ (applyCommitted s isLeader).1.votes = s.votes := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.role = st.role
        ∧ (applyCommitted.go isLeader st obs fuel).1.votes = st.votes from
    this s [] (s.commit - s.applied).toNat
  intro st obs fuel
  induction fuel generalizing st obs with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      unfold applyCommitted.go
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · exact ih _ _

/-- If `handleOut` yields a `.candidate` state, then either:
    (a) it started a new election (`votes = setBit8 0 cfg.id`, `votedFor = some cfg.id`),
    (b) it accepted a granted `VoteReply` from `fromNode` (`inp = .msg fromNode (.voteReply s.term true)`,
        `s.role = .candidate`, `out.state.term = s.term`, `out.state.votes = setBit8 s.votes fromNode`), or
    (c) `s` was already a `.candidate` with the same `term` and `votes`. -/
private theorem handleOut_candidate_votes (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hcand : (handleOut cfg s now rand inp).state.role = .candidate) :
    let out := handleOut cfg s now rand inp
    (out.state.votes = setBit8 0 cfg.id ∧ out.state.votedFor = some cfg.id)
      ∨ (∃ fromNode, inp = .msg fromNode (.voteReply s.term true)
          ∧ s.role = .candidate ∧ out.state.term = s.term
          ∧ out.state.votes = setBit8 s.votes fromNode)
      ∨ (s.role = .candidate ∧ out.state.term = s.term ∧ out.state.votes = s.votes) := by
  unfold handleOut at hcand ⊢
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only at hcand ⊢
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte] at hcand ⊢
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte] at hcand ⊢
          exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
          exact Or.inl ⟨trivial, trivial⟩
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte] at hcand ⊢
          by_cases hnl : (s.role != .leader) = true
          · simp only [hnl, ↓reduceIte] at hcand ⊢; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
          · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hcand ⊢; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
          exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
  | request reqId arg =>
      dsimp only at hcand ⊢
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte] at hcand ⊢
        exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
        have hrole : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        split at hcand
        · split at hcand <;> simp [hrole] at hcand
        · split at hcand <;> simp [hrole] at hcand
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only at hcand ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hcand ⊢ <;>
          · split at hcand
            · rename_i hw; simp only [hw, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
            · rename_i hnw; simp only [hnw, Bool.false_eq_true, ↓reduceIte]
              split at hcand
              · rename_i hlt; simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
              · rename_i hnlt; simp only [hnlt, ↓reduceIte]
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand ⊢
                  split at hcand <;> cases hcand
                · simp only [hgt, ↓reduceIte] at hcand ⊢
                  split at hcand
                  · rename_i hcv; simp only [hcv, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
                  · rename_i hncv; simp only [hncv, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
      | voteReply term granted =>
          dsimp only at hcand ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand; cases hcand
          · simp only [hgt, ↓reduceIte] at hcand ⊢
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte] at hcand ⊢
              exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
              have hcandS : s.role = .candidate := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                exact hign.1.1
              have htermS : term = s.term := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                exact hign.1.2
              have hgrS : granted = true := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                cases granted
                · exact absurd rfl hign.2
                · rfl
              by_cases hmaj : popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes
              · simp only [hmaj, ↓reduceIte] at hcand; cases hcand
              · simp only [hmaj, ↓reduceIte] at hcand ⊢
                exact Or.inr (Or.inl ⟨fromNode, by rw [htermS, hgrS], hcandS, trivial, rfl⟩)
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          dsimp only at hcand ⊢
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte] at hcand ⊢
            exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
          · simp only [hlt, ↓reduceIte] at hcand ⊢
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand
              split at hcand
              · cases hcand
              · dsimp only at hcand
                rw [(applyCommitted_role_votes _ false).1] at hcand; cases hcand
            · simp only [hgt, ↓reduceIte] at hcand
              split at hcand
              · cases hcand
              · dsimp only at hcand
                rw [(applyCommitted_role_votes _ false).1] at hcand; cases hcand
      | appendReply term ok matchIdx sentAt =>
          dsimp only at hcand ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand; cases hcand
          · simp only [hgt, ↓reduceIte] at hcand ⊢
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte] at hcand ⊢
              exact Or.inr (Or.inr ⟨hcand, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcand
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign
                exact hign.1
              split at hcand
              · dsimp only at hcand
                rw [(applyCommitted_role_votes _ true).1] at hcand
                simp [hle] at hcand
              · simp [hle] at hcand

/-- If `handleOut` yields a `.leader` state, then either:
    (a) `s` was already a `.leader` in the same term, or
    (b) `inp = .msg fromNode (.voteReply s.term true)` with `s.role = .candidate`,
        `out.state.term = s.term`, and `popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes`. -/
private theorem handleOut_leader_origin (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hlead : (handleOut cfg s now rand inp).state.role = .leader) :
    let out := handleOut cfg s now rand inp
    (s.role = .leader ∧ out.state.term = s.term)
      ∨ (∃ fromNode, inp = .msg fromNode (.voteReply s.term true)
          ∧ s.role = .candidate ∧ out.state.term = s.term
          ∧ popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes) := by
  unfold handleOut at hlead ⊢
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only at hlead ⊢
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte] at hlead ⊢
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hlead; cases hlead
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte] at hlead ⊢
          by_cases hnl : (s.role != .leader) = true
          · simp only [hnl, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
          · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
  | request reqId arg =>
      dsimp only at hlead ⊢
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
        have hle : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        by_cases hrd : ((arg &&& 1) == 1) = true
        · simp only [hrd, ↓reduceIte] at hlead ⊢
          split <;> exact Or.inl ⟨hle, rfl⟩
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
          split <;> exact Or.inl ⟨hle, rfl⟩
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only at hlead ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hlead ⊢ <;>
          · split at hlead
            · rename_i hw; simp only [hw, ↓reduceIte]; exact Or.inl ⟨hlead, trivial⟩
            · rename_i hnw; simp only [hnw, Bool.false_eq_true, ↓reduceIte]
              split at hlead
              · rename_i hlt; simp only [hlt, ↓reduceIte]; exact Or.inl ⟨hlead, trivial⟩
              · rename_i hnlt; simp only [hnlt, ↓reduceIte]
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead
                  split at hlead <;> cases hlead
                · simp only [hgt, ↓reduceIte] at hlead ⊢
                  split at hlead
                  · rename_i hcv; simp only [hcv, ↓reduceIte]; exact Or.inl ⟨hlead, trivial⟩
                  · rename_i hncv; simp only [hncv, Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨hlead, trivial⟩
      | voteReply term granted =>
          dsimp only at hlead ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead; cases hlead
          · simp only [hgt, ↓reduceIte] at hlead ⊢
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
              have hcandS : s.role = .candidate := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                exact hign.1.1
              have htermS : term = s.term := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                exact hign.1.2
              have hgrS : granted = true := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                cases granted
                · exact absurd rfl hign.2
                · rfl
              by_cases hmaj : popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes
              · simp only [hmaj, ↓reduceIte] at hlead ⊢
                exact Or.inr ⟨fromNode, by rw [htermS, hgrS], hcandS, trivial, hmaj⟩
              · simp only [hmaj, ↓reduceIte] at hlead
                rw [hcandS] at hlead; cases hlead
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          dsimp only at hlead ⊢
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
          · simp only [hlt, ↓reduceIte] at hlead ⊢
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead
              split at hlead
              · cases hlead
              · dsimp only at hlead
                rw [(applyCommitted_role_votes _ false).1] at hlead; cases hlead
            · simp only [hgt, ↓reduceIte] at hlead
              split at hlead
              · cases hlead
              · dsimp only at hlead
                rw [(applyCommitted_role_votes _ false).1] at hlead; cases hlead
      | appendReply term ok matchIdx sentAt =>
          dsimp only at hlead ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead; cases hlead
          · simp only [hgt, ↓reduceIte] at hlead ⊢
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte] at hlead ⊢; exact Or.inl ⟨hlead, trivial⟩
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign
                exact hign.1
              split
              · exact Or.inl ⟨hle, (applyCommitted_term_vf _ true).1⟩
              · exact Or.inl ⟨hle, rfl⟩

-- ============================================================================
-- Inductive Vote-Uniqueness Invariant across `input`, `crash`, `partialStep`, `torn`
-- ============================================================================

/-- Combined election-safety invariant over a Raft cluster (parameterized by cluster size `n`). -/
def ElectionInv (n : UInt8) (c : Cluster) : Prop :=
  ∃ voted : UInt32 → NodeId → NodeId → Prop,
    (∀ t v c₁ c₂, voted t v c₁ → voted t v c₂ → c₁ = c₂)
    ∧ (∀ v cand, (c.stable v).votedFor = some cand → voted (c.stable v).term v cand)
    ∧ (∀ t v cand, voted t v cand →
        t ≤ (c.stable v).term ∧ (t = (c.stable v).term → (c.stable v).votedFor = some cand))
    ∧ (∀ t v cand, c.sent { src := v, dst := cand, msg := .voteReply t true } →
        v.toNat < n.toNat ∧ voted t v cand)
    ∧ (∀ i, (c.nodes i).role = .candidate →
        ∀ b : Nat, b < 8 → bitSet (c.nodes i).votes b.toUInt8 = true →
          b < n.toNat ∧ voted (c.nodes i).term b.toUInt8 i)
    ∧ (∀ i, (c.nodes i).role = .leader → c.elected (c.nodes i).term i)
    ∧ (∀ t i, c.elected t i →
        ∃ mask : UInt8,
          popcount8 mask ≥ majority n ∧
          ∀ b : Nat, b < 8 → bitSet mask b.toUInt8 = true →
            b < n.toNat ∧ voted t b.toUInt8 i)

private theorem electionInv_initial {n : UInt8} {c : Cluster} (h : Initial c) :
    ElectionInv n c := by
  refine ⟨fun _ _ _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hf; exact False.elim hf
  · intro v cand hv; rw [h.2.1 v] at hv; cases hv
  · intro _ _ _ hf; exact False.elim hf
  · intro t v cand hs; exact False.elim (h.2.2.1 _ hs)
  · intro i hr; rw [h.1 i] at hr; cases hr
  · intro i hr; rw [h.1 i] at hr; cases hr
  · intro t i he; exact False.elim (h.2.2.2 t i he)

private theorem electionInv_step {n : UInt8} (hn : n.toNat ≤ 8) {c c' : Cluster}
    (hm : StateMatchesStable c) (hinv : ElectionInv n c) (hstep : Step n .none c c') :
    ElectionInv n c' := by
  obtain ⟨voted, hfunc, hstab, hbound, hsent, hcand, hlead, helec⟩ := hinv
  have hmono := (stateMatchesStable_step hm hstep).2
  -- Helper: given a step touching only node `i` whose stable state preserves same-term votes,
  -- lifting `voted` to `voted'` preserves (1), (2), (3).
  have hbase : ∀ (i : NodeId),
      (∀ v, v ≠ i → c'.stable v = c.stable v) →
      (∀ c₁, (c.stable i).votedFor = some c₁ →
        (c'.stable i).term = (c.stable i).term →
        (c'.stable i).votedFor = some c₁) →
      let voted' : UInt32 → NodeId → NodeId → Prop :=
        fun t v cand =>
          voted t v cand ∨ (v = i ∧ t = (c'.stable i).term ∧ (c'.stable i).votedFor = some cand)
      (∀ t v c₁ c₂, voted' t v c₁ → voted' t v c₂ → c₁ = c₂)
        ∧ (∀ v cand, (c'.stable v).votedFor = some cand → voted' (c'.stable v).term v cand)
        ∧ (∀ t v cand, voted' t v cand →
            t ≤ (c'.stable v).term ∧ (t = (c'.stable v).term → (c'.stable v).votedFor = some cand)) := by
    intro i hother hsame
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t v c₁ c₂ h1 h2
      rcases h1 with h1 | ⟨rfl, rfl, hv1⟩
      · rcases h2 with h2 | ⟨rfl, ht2, hv2⟩
        · exact hfunc t v c₁ c₂ h1 h2
        · have hb := hbound t v c₁ h1
          have hle := hmono v
          rw [ht2] at hb
          have hteq : (c'.stable v).term = (c.stable v).term :=
            UInt32.toNat_inj.mp (Nat.le_antisymm
              (UInt32.le_iff_toNat_le.mp hb.1)
              (UInt32.le_iff_toNat_le.mp hle))
          have hvold : (c.stable v).votedFor = some c₁ := hb.2 hteq
          have hvnew : (c'.stable v).votedFor = some c₁ := hsame c₁ hvold hteq
          rw [hvnew] at hv2
          exact Option.some.inj hv2
      · rcases h2 with h2 | ⟨_, _, hv2⟩
        · have hb := hbound _ v c₂ h2
          have hle := hmono v
          have hteq : (c'.stable v).term = (c.stable v).term :=
            UInt32.toNat_inj.mp (Nat.le_antisymm
              (UInt32.le_iff_toNat_le.mp hb.1)
              (UInt32.le_iff_toNat_le.mp hle))
          have hvold : (c.stable v).votedFor = some c₂ := hb.2 hteq
          have hvnew : (c'.stable v).votedFor = some c₂ := hsame c₂ hvold hteq
          rw [hvnew] at hv1
          exact (Option.some.inj hv1).symm
        · rw [hv1] at hv2
          exact Option.some.inj hv2
    · intro v cand hv
      by_cases hvi : v = i
      · subst hvi; exact Or.inr ⟨rfl, rfl, hv⟩
      · rw [hother v hvi] at hv ⊢
        exact Or.inl (hstab v cand hv)
    · intro t v cand hv
      rcases hv with hv | ⟨rfl, rfl, hvf⟩
      · have hb := hbound t v cand hv
        refine ⟨UInt32.le_trans hb.1 (hmono v), ?_⟩
        intro hteq
        by_cases hvi : v = i
        · subst hvi
          have hsameTerm : (c'.stable v).term = (c.stable v).term :=
            UInt32.toNat_inj.mp (Nat.le_antisymm
              (UInt32.le_iff_toNat_le.mp (by rw [← hteq]; exact hb.1))
              (UInt32.le_iff_toNat_le.mp (hmono v)))
          exact hsame cand (hb.2 (hteq.trans hsameTerm)) hsameTerm
        · rw [hother v hvi] at hteq ⊢
          exact hb.2 hteq
      · exact ⟨UInt32.le_refl _, fun _ => hvf⟩
  cases hstep with
  | input i now rand inp hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
      have hstab_i : (stepInputCluster n .none c i now rand inp).stable i =
          applyWalRecords (c.stable i) out.walOps := by
        simp [stepInputCluster, updateFn_self, hns, out]
      have hbase' := hbase i
        (fun v hv => by simp [stepInputCluster, updateFn_other _ _ hv])
        (fun c₁ hvc hteq => by
          rw [hstab_i] at hteq ⊢
          have hlen : out.walOps.take out.walOps.length = out.walOps := List.take_length
          rw [← hlen] at hteq ⊢
          exact handleOut_same_term_preserves_vote { id := i, nodes := n, bug := .none }
            (c.nodes i) (c.stable i) now rand inp hnb (hm i) c₁ hvc out.walOps.length hteq)
      refine ⟨fun t v cand =>
          voted t v cand ∨ (v = i ∧ t = ((stepInputCluster n .none c i now rand inp).stable i).term
            ∧ ((stepInputCluster n .none c i now rand inp).stable i).votedFor = some cand),
        hbase'.1, hbase'.2.1, hbase'.2.2, ?_, ?_, ?_, ?_⟩
      · -- (4) sent VoteReply(t, true)
        intro t v cand hmem
        simp only [stepInputCluster, addSends] at hmem
        rcases hmem with hold | ⟨rfl, hnew⟩
        · obtain ⟨hvlt, hvv⟩ := hsent t v cand hold
          exact ⟨hvlt, Or.inl hvv⟩
        · refine ⟨hi, Or.inr ⟨rfl, ?_, ?_⟩⟩
          · have hvr := handleOut_send_voteReply_true { id := v, nodes := n, bug := .none }
              (c.nodes v) now rand inp cand t hnew
            rw [hstab_i, hcore.2.1, hvr.1]
          · have hvr := handleOut_send_voteReply_true { id := v, nodes := n, bug := .none }
              (c.nodes v) now rand inp cand t hnew
            rw [hstab_i, hcore.2.2.1, hvr.2]
      · -- (5) candidate votes bitmask
        intro j hcj b hb8 hbit
        by_cases hji : j = i
        · subst hji
          simp only [stepInputCluster, updateFn_self] at hcj hbit ⊢
          have horig := handleOut_candidate_votes { id := j, nodes := n, bug := .none }
            (c.nodes j) now rand inp hnb hcj
          rcases horig with ⟨hvotes, hvf⟩ | ⟨fromNode, hinp, hcandS, htermS, hvotes⟩ | ⟨hcandS, htermS, hvotes⟩
          · rw [hvotes] at hbit
            have hlt8 : j.toNat < 8 := Nat.lt_of_lt_of_le hi hn
            rw [bitSet_setBit8 0 j hlt8 b hb8, bitSet_zero b hb8] at hbit
            rcases hbit with hf | rfl
            · cases hf
            · have hbEq : j.toNat.toUInt8 = j := UInt8.ofNat_toNat
              refine ⟨hi, Or.inr ⟨hbEq, ?_, ?_⟩⟩
              · simp only [hns, Bool.false_eq_true, ↓reduceIte]; exact hcore.2.1.symm
              · simp only [hns, Bool.false_eq_true, ↓reduceIte]; rw [hcore.2.2.1, hvf]
          · rw [hvotes] at hbit
            rw [hinp] at hvalid
            obtain ⟨hflt, hfv⟩ := hsent (c.nodes j).term fromNode j hvalid
            have hflt8 : fromNode.toNat < 8 := Nat.lt_of_lt_of_le hflt hn
            rw [bitSet_setBit8 (c.nodes j).votes fromNode hflt8 b hb8] at hbit
            rcases hbit with hold | rfl
            · obtain ⟨hblt, hbv⟩ := hcand j hcandS b hb8 hold
              rw [htermS]
              exact ⟨hblt, Or.inl hbv⟩
            · have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
              rw [htermS, hfn]
              exact ⟨hflt, Or.inl hfv⟩
          · rw [hvotes] at hbit
            obtain ⟨hblt, hbv⟩ := hcand j hcandS b hb8 hbit
            rw [htermS]
            exact ⟨hblt, Or.inl hbv⟩
        · simp only [stepInputCluster, updateFn_other _ _ hji] at hcj hbit ⊢
          obtain ⟨hblt, hbv⟩ := hcand j hcj b hb8 hbit
          exact ⟨hblt, Or.inl hbv⟩
      · -- (6) current leader is in `elected`
        intro j hlj
        by_cases hji : j = i
        · subst hji
          simp only [stepInputCluster, updateFn_self, addElected] at hlj ⊢
          exact Or.inr ⟨trivial, hlj, trivial⟩
        · simp only [stepInputCluster, updateFn_other _ _ hji, addElected] at hlj ⊢
          exact Or.inl (hlead j hlj)
      · -- (7) elected `(t, j)` has a majority mask
        intro t j hej
        simp only [stepInputCluster, addElected] at hej
        rcases hej with hold | ⟨rfl, hlj, htj⟩
        · obtain ⟨mask, hmaj, hbits⟩ := helec t j hold
          exact ⟨mask, hmaj, fun b hb8 hbit =>
            let ⟨hblt, hbv⟩ := hbits b hb8 hbit
            ⟨hblt, Or.inl hbv⟩⟩
        · have horig := handleOut_leader_origin { id := j, nodes := n, bug := .none }
            (c.nodes j) now rand inp hnb hlj
          rcases horig with ⟨hleS, htermS⟩ | ⟨fromNode, hinp, hcandS, htermS, hmaj⟩
          · have hold : c.elected t j := by
              rw [← htj, htermS]; exact hlead j hleS
            obtain ⟨mask, hmaj, hbits⟩ := helec t j hold
            exact ⟨mask, hmaj, fun b hb8 hbit =>
              let ⟨hblt, hbv⟩ := hbits b hb8 hbit
              ⟨hblt, Or.inl hbv⟩⟩
          · rw [hinp] at hvalid
            obtain ⟨hflt, hfv⟩ := hsent (c.nodes j).term fromNode j hvalid
            have hflt8 : fromNode.toNat < 8 := Nat.lt_of_lt_of_le hflt hn
            refine ⟨setBit8 (c.nodes j).votes fromNode, hmaj, ?_⟩
            intro b hb8 hbit
            rw [bitSet_setBit8 (c.nodes j).votes fromNode hflt8 b hb8] at hbit
            rcases hbit with hold | rfl
            · obtain ⟨hblt, hbv⟩ := hcand j hcandS b hb8 hold
              rw [← htj, htermS]
              exact ⟨hblt, Or.inl hbv⟩
            · have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
              rw [← htj, htermS, hfn]
              exact ⟨hflt, Or.inl hfv⟩
  | crash i hi =>
      refine ⟨voted, hfunc, hstab, hbound, hsent, ?_, ?_, helec⟩
      · intro j hcj b hb8 hbit
        by_cases hji : j = i
        · subst hji; simp [updateFn_self, bootState] at hcj
        · simp only [updateFn_other _ _ hji] at hcj hbit ⊢
          exact hcand j hcj b hb8 hbit
      · intro j hlj
        by_cases hji : j = i
        · subst hji; simp [updateFn_self, bootState] at hlj
        · simp only [updateFn_other _ _ hji] at hlj ⊢
          exact hlead j hlj
  | partialStep i now rand inp k hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
      have hstab_i : (stepPartialCluster n .none c i now rand inp k).stable i =
          applyWalRecords (c.stable i) out.walOps := by
        simp [stepPartialCluster, updateFn_self, hns, out]
      have hbase' := hbase i
        (fun v hv => by simp [stepPartialCluster, updateFn_other _ _ hv])
        (fun c₁ hvc hteq => by
          rw [hstab_i] at hteq ⊢
          have hlen : out.walOps.take out.walOps.length = out.walOps := List.take_length
          rw [← hlen] at hteq ⊢
          exact handleOut_same_term_preserves_vote { id := i, nodes := n, bug := .none }
            (c.nodes i) (c.stable i) now rand inp hnb (hm i) c₁ hvc out.walOps.length hteq)
      refine ⟨fun t v cand =>
          voted t v cand ∨ (v = i ∧ t = ((stepPartialCluster n .none c i now rand inp k).stable i).term
            ∧ ((stepPartialCluster n .none c i now rand inp k).stable i).votedFor = some cand),
        hbase'.1, hbase'.2.1, hbase'.2.2, ?_, ?_, ?_, ?_⟩
      · intro t v cand hmem
        simp only [stepPartialCluster, addSends] at hmem
        rcases hmem with hold | ⟨rfl, hnew⟩
        · obtain ⟨hvlt, hvv⟩ := hsent t v cand hold
          exact ⟨hvlt, Or.inl hvv⟩
        · have hnew' := List.mem_of_mem_take hnew
          refine ⟨hi, Or.inr ⟨rfl, ?_, ?_⟩⟩
          · have hvr := handleOut_send_voteReply_true { id := v, nodes := n, bug := .none }
              (c.nodes v) now rand inp cand t hnew'
            rw [hstab_i, hcore.2.1, hvr.1]
          · have hvr := handleOut_send_voteReply_true { id := v, nodes := n, bug := .none }
              (c.nodes v) now rand inp cand t hnew'
            rw [hstab_i, hcore.2.2.1, hvr.2]
      · intro j hcj b hb8 hbit
        by_cases hji : j = i
        · subst hji; simp [stepPartialCluster, updateFn_self, bootState] at hcj
        · simp only [stepPartialCluster, updateFn_other _ _ hji] at hcj hbit ⊢
          obtain ⟨hblt, hbv⟩ := hcand j hcj b hb8 hbit
          exact ⟨hblt, Or.inl hbv⟩
      · intro j hlj
        by_cases hji : j = i
        · subst hji; simp [stepPartialCluster, updateFn_self, bootState] at hlj
        · simp only [stepPartialCluster, updateFn_other _ _ hji] at hlj ⊢
          exact Or.inl (hlead j hlj)
      · intro t j hej
        simp only [stepPartialCluster, addElected] at hej
        rcases hej with hold | ⟨rfl, hlj, htj⟩
        · obtain ⟨mask, hmaj, hbits⟩ := helec t j hold
          exact ⟨mask, hmaj, fun b hb8 hbit =>
            let ⟨hblt, hbv⟩ := hbits b hb8 hbit
            ⟨hblt, Or.inl hbv⟩⟩
        · have horig := handleOut_leader_origin { id := j, nodes := n, bug := .none }
            (c.nodes j) now rand inp hnb hlj
          rcases horig with ⟨hleS, htermS⟩ | ⟨fromNode, hinp, hcandS, htermS, hmaj⟩
          · have hold : c.elected t j := by
              rw [← htj, htermS]; exact hlead j hleS
            obtain ⟨mask, hmaj, hbits⟩ := helec t j hold
            exact ⟨mask, hmaj, fun b hb8 hbit =>
              let ⟨hblt, hbv⟩ := hbits b hb8 hbit
              ⟨hblt, Or.inl hbv⟩⟩
          · rw [hinp] at hvalid
            obtain ⟨hflt, hfv⟩ := hsent (c.nodes j).term fromNode j hvalid
            have hflt8 : fromNode.toNat < 8 := Nat.lt_of_lt_of_le hflt hn
            refine ⟨setBit8 (c.nodes j).votes fromNode, hmaj, ?_⟩
            intro b hb8 hbit
            rw [bitSet_setBit8 (c.nodes j).votes fromNode hflt8 b hb8] at hbit
            rcases hbit with hold | rfl
            · obtain ⟨hblt, hbv⟩ := hcand j hcandS b hb8 hold
              rw [← htj, htermS]
              exact ⟨hblt, Or.inl hbv⟩
            · have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
              rw [← htj, htermS, hfn]
              exact ⟨hflt, Or.inl hfv⟩
  | torn i now rand inp k hi hvalid hk =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hbase' := hbase i
        (fun v hv => by simp [stepTornCluster, updateFn_other _ _ hv])
        (fun c₁ hvc hteq => by
          simp only [stepTornCluster, updateFn_self] at hteq ⊢
          exact handleOut_same_term_preserves_vote { id := i, nodes := n, bug := .none }
            (c.nodes i) (c.stable i) now rand inp hnb (hm i) c₁ hvc k hteq)
      refine ⟨fun t v cand =>
          voted t v cand ∨ (v = i ∧ t = ((stepTornCluster n .none c i now rand inp k).stable i).term
            ∧ ((stepTornCluster n .none c i now rand inp k).stable i).votedFor = some cand),
        hbase'.1, hbase'.2.1, hbase'.2.2, ?_, ?_, ?_, ?_⟩
      · intro t v cand hmem
        obtain ⟨hvlt, hvv⟩ := hsent t v cand hmem
        exact ⟨hvlt, Or.inl hvv⟩
      · intro j hcj b hb8 hbit
        by_cases hji : j = i
        · subst hji; simp [stepTornCluster, updateFn_self, bootState] at hcj
        · simp only [stepTornCluster, updateFn_other _ _ hji] at hcj hbit ⊢
          obtain ⟨hblt, hbv⟩ := hcand j hcj b hb8 hbit
          exact ⟨hblt, Or.inl hbv⟩
      · intro j hlj
        by_cases hji : j = i
        · subst hji; simp [stepTornCluster, updateFn_self, bootState] at hlj
        · simp only [stepTornCluster, updateFn_other _ _ hji] at hlj ⊢
          exact hlead j hlj
      · intro t j hej
        obtain ⟨mask, hmaj, hbits⟩ := helec t j hej
        exact ⟨mask, hmaj, fun b hb8 hbit =>
          let ⟨hblt, hbv⟩ := hbits b hb8 hbit
          ⟨hblt, Or.inl hbv⟩⟩

/-- Every reachable cluster under `bug = .none` (with `n ≤ 8`) satisfies `ElectionInv`. -/
theorem reachable_electionInv {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) : ElectionInv n c := by
  obtain ⟨c₀, hinit, hsteps⟩ := h
  induction hsteps with
  | refl => exact electionInv_initial hinit
  | @tail b _ hprev hstep ih =>
      exact electionInv_step hn (reachable_stateMatchesStable ⟨c₀, hinit, hprev⟩) ih hstep

-- ============================================================================
-- RAFT-1: Election Safety (history form and state form)
-- ============================================================================

/-- RAFT-1 (history form, `TwoLeaders` monitor property): across any reachable run under
    `bug = .none` (with `n ≤ 8`), no two distinct nodes are ever elected in the same term. -/
theorem election_safety_history {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) (t : UInt32) (i j : NodeId)
    (hi : c.elected t i) (hj : c.elected t j) : i = j := by
  obtain ⟨voted, hfunc, _, _, _, _, _, helec⟩ := reachable_electionInv hn h
  obtain ⟨maskI, hmajI, hbitsI⟩ := helec t i hi
  obtain ⟨maskJ, hmajJ, hbitsJ⟩ := helec t j hj
  have hlenI : ((List.range n.toNat).filter (fun b => bitSet maskI b.toUInt8)).length * 2 > n.toNat := by
    rw [← popcount8_eq_range_n n hn maskI (fun b hb8 hbit => (hbitsI b hb8 hbit).1)]
    unfold majority at hmajI
    omega
  have hlenJ : ((List.range n.toNat).filter (fun b => bitSet maskJ b.toUInt8)).length * 2 > n.toNat := by
    rw [← popcount8_eq_range_n n hn maskJ (fun b hb8 hbit => (hbitsJ b hb8 hbit).1)]
    unfold majority at hmajJ
    omega
  obtain ⟨x, hxlt, hxI, hxJ⟩ :=
    majority_intersection n.toNat (fun b => bitSet maskI b.toUInt8) (fun b => bitSet maskJ b.toUInt8)
      hlenI hlenJ
  have hx8 : x < 8 := Nat.lt_of_lt_of_le hxlt hn
  exact hfunc t x.toUInt8 i j (hbitsI x hx8 hxI).2 (hbitsJ x hx8 hxJ).2

/-- RAFT-1 (state form, RFC-0011): in any reachable cluster under `bug = .none` (with `n ≤ 8`),
    any two simultaneous leaders in the same term are equal. -/
theorem election_safety {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) (i j : NodeId)
    (hi : (c.nodes i).role = .leader) (hj : (c.nodes j).role = .leader)
    (ht : (c.nodes i).term = (c.nodes j).term) : i = j := by
  obtain ⟨_, _, _, _, _, _, hlead, _⟩ := reachable_electionInv hn h
  have hei := hlead i hi
  have hej := hlead j hj
  rw [← ht] at hej
  exact election_safety_history hn h (c.nodes i).term i j hei hej

end Bloodline.Proofs.Raft
