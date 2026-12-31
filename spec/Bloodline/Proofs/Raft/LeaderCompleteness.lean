import Bloodline.Proofs.Raft.LogMatching

namespace Bloodline.Proofs.Raft

open Bloodline.Engine
open Bloodline.Monitor
open Bloodline.Raft

-- ============================================================================
-- Layer 1: Log term monotonicity, up-to-date order, and strong-induction engine
-- ============================================================================

/-- Entry terms in a log are monotonically non-decreasing. -/
def logTermsMono (L : List LogEntry) : Prop :=
  ∀ (j₁ j₂ : Nat) (e₁ e₂ : LogEntry), j₁ ≤ j₂ → L[j₁]? = some e₁ → L[j₂]? = some e₂ → e₁.term ≤ e₂.term

/-- Raft up-to-date order between two logs (`Step.lean#isUpToDate`). -/
def logGE (L₁ L₂ : List LogEntry) : Prop :=
  lastLogTerm L₂ < lastLogTerm L₁ ∨ (lastLogTerm L₁ = lastLogTerm L₂ ∧ L₂.length ≤ L₁.length)

theorem logTermsMono_nil : logTermsMono [] := by
  intro j₁ _ _ _ _ h1 _; cases h1

theorem logTermsMono_take {L : List LogEntry} (h : logTermsMono L) (m : Nat) :
    logTermsMono (L.take m) := by
  intro j₁ j₂ e₁ e₂ hle h1 h2
  have hj1 : j₁ < m := by
    cases Nat.lt_or_ge j₁ m with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none (by simp; omega)] at h1; cases h1
  have hj2 : j₂ < m := by
    cases Nat.lt_or_ge j₂ m with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
  rw [List.getElem?_take_of_lt hj1] at h1
  rw [List.getElem?_take_of_lt hj2] at h2
  exact h j₁ j₂ e₁ e₂ hle h1 h2

theorem logTermsMono_append_singleton {L : List LogEntry} {e : LogEntry}
    (h : logTermsMono L) (hle : ∀ e' ∈ L, e'.term ≤ e.term) :
    logTermsMono (L ++ [e]) := by
  intro j₁ j₂ e₁ e₂ hj h1 h2
  by_cases h2lt : j₂ < L.length
  · have h1lt : j₁ < L.length := Nat.lt_of_le_of_lt hj h2lt
    rw [List.getElem?_append_left h1lt] at h1
    rw [List.getElem?_append_left h2lt] at h2
    exact h j₁ j₂ e₁ e₂ hj h1 h2
  · have h2eq : j₂ = L.length := by
      cases Nat.lt_or_ge j₂ (L.length + 1) with
      | inl hlt => omega
      | inr hge =>
          have hnone : (L ++ [e])[j₂]? = none := List.getElem?_eq_none (by simp; omega)
          rw [hnone] at h2; cases h2
    subst h2eq
    have he2 : e₂ = e := by
      have : (L ++ [e])[L.length]? = some e := by simp
      rw [this] at h2; exact (Option.some.inj h2).symm
    subst he2
    by_cases h1lt : j₁ < L.length
    · rw [List.getElem?_append_left h1lt] at h1
      have hmem : e₁ ∈ L := by
        rw [List.getElem?_eq_getElem h1lt] at h1
        have := Option.some.inj h1
        rw [← this]
        exact List.getElem_mem h1lt
      exact hle e₁ hmem
    · have h1eq : j₁ = L.length := by omega
      subst h1eq
      have : (L ++ [e₂])[L.length]? = some e₂ := by simp
      rw [this] at h1
      have he1 : e₁ = e₂ := (Option.some.inj h1).symm
      subst he1
      exact UInt32.le_refl _

private theorem lastLogTerm_eq_last {L : List LogEntry} (hne : L ≠ []) (hbd : L.length < UInt64.size) :
    ∃ e, logEntryAt L L.length = some e ∧ lastLogTerm L = e.term := by
  have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlt : L.length - 1 < L.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hidx : (lastLogIndex L).toNat = L.length := by
    unfold lastLogIndex
    exact Nat.mod_eq_of_lt hbd
  have hlook : logEntryAt L L.length = some (L[L.length - 1]'hlt) := by
    have ⟨m, hm⟩ : ∃ m, L.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hlt' : m < L.length := by omega
    have h1 : logEntryAt L L.length = L[m]? := by rw [hm]; rfl
    rw [h1, List.getElem?_eq_getElem hlt']
    congr 1
    grind
  refine ⟨L[L.length - 1]'hlt, hlook, ?_⟩
  unfold lastLogTerm termAt
  rw [logAt_eq_logEntryAt, hidx, hlook]

private theorem logEntryAt_term_le_lastLogTerm {L : List LogEntry} {k : Nat} {e : LogEntry}
    (hmono : logTermsMono L) (hbd : L.length < UInt64.size) (he : logEntryAt L k = some e) :
    e.term ≤ lastLogTerm L ∧ 1 ≤ k ∧ k ≤ L.length := by
  cases k with
  | zero => simp [logEntryAt] at he
  | succ m =>
      simp only [logEntryAt] at he
      have hmlt : m < L.length := by
        cases Nat.lt_or_ge m L.length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at he; cases he
      have hne : L ≠ [] := by intro hnil; subst hnil; simp at hmlt
      obtain ⟨elast, hlast, hlt_eq⟩ := lastLogTerm_eq_last hne hbd
      have hlast_idx : L[L.length - 1]? = some elast := by
        cases hlen : L.length with
        | zero => omega
        | succ p => simp only [logEntryAt] at hlast; simpa [hlen] using hlast
      have hle := hmono m (L.length - 1) e elast (by omega) he hlast_idx
      rw [← hlt_eq] at hle
      exact ⟨hle, by omega, by omega⟩

private theorem isUpToDate_implies_logGE {L₁ L₂ : List LogEntry}
    (hbd1 : L₁.length < UInt64.size) (hbd2 : L₂.length < UInt64.size)
    (h : isUpToDate (lastLogTerm L₁) (lastLogIndex L₁) (lastLogTerm L₂) (lastLogIndex L₂) = true) :
    logGE L₁ L₂ := by
  unfold isUpToDate at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hgt | ⟨heq, hge⟩
  · exact Or.inl hgt
  · right
    refine ⟨heq, ?_⟩
    change lastLogIndex L₂ ≤ lastLogIndex L₁ at hge
    rw [UInt64.le_iff_toNat_le] at hge
    unfold lastLogIndex at hge
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbd1, Nat.mod_eq_of_lt hbd2] at hge
    exact hge

private theorem logEntryAt_eq_of_take_eq {L₁ L₂ : List LogEntry} {m k : Nat} {e : LogEntry}
    (hkm : k ≤ m) (htake : L₁.take m = L₂.take m) (he : logEntryAt L₁ k = some e) :
    logEntryAt L₂ k = some e := by
  cases k with
  | zero => simp [logEntryAt] at he
  | succ j =>
      simp only [logEntryAt] at he ⊢
      have hj : j < m := by omega
      have h1 : (L₁.take m)[j]? = some e := by rw [List.getElem?_take_of_lt hj]; exact he
      rw [htake, List.getElem?_take_of_lt hj] at h1
      exact h1

/-- Key up-to-date lemma: if `L_cand` is at least as up-to-date as `L_v` (which holds `(k, e)`
    with `e.term = t_c`), and every earlier term `t' ∈ (t_c, t)` already satisfies leader completeness
    for `(k, e)`, then `L_cand` also holds `(k, e)`. -/
private theorem upToDate_preserves_committed
    {blessed : List LogEntry → Prop}
    (hmono : ∀ L, blessed L → logTermsMono L)
    (hbd : ∀ L, blessed L → L.length < UInt64.size)
    (hsameTerm : ∀ L₁ L₂ m₁ m₂ e₁ e₂, blessed L₁ → blessed L₂ →
      logEntryAt L₁ m₁ = some e₁ → logEntryAt L₂ m₂ = some e₂ →
      e₁.term = e₂.term → m₁ ≤ m₂ → L₁.take m₁ = L₂.take m₁)
    {t_c t : UInt32} {k : Nat} {e : LogEntry}
    (he_term : e.term = t_c)
    {L_cand L_v : List LogEntry}
    (hblC : blessed L_cand) (hblV : blessed L_v)
    (hC_lt : ∀ e' ∈ L_cand, e'.term < t)
    (hV_has : logEntryAt L_v k = some e)
    (hge : logGE L_cand L_v)
    (hih : ∀ t' : UInt32, t_c < t' → t' < t →
      ∀ L, blessed L → (∃ m e', logEntryAt L m = some e' ∧ e'.term = t') →
        logEntryAt L k = some e) :
    logEntryAt L_cand k = some e := by
  have hv_le := logEntryAt_term_le_lastLogTerm (hmono L_v hblV) (hbd L_v hblV) hV_has
  rw [he_term] at hv_le
  have hVne : L_v ≠ [] := by
    intro hnil; subst hnil; cases k with | zero => simp [logEntryAt] at hV_has | succ j => simp [logEntryAt] at hV_has
  have hCne : L_cand ≠ [] := by
    intro hnil; subst hnil
    rcases hge with hgt | ⟨_, hlen⟩
    · simp [lastLogTerm, termAt, logAt] at hgt
    · simp only [List.length_nil] at hlen
      have := hv_le.2.1; have := hv_le.2.2; omega
  obtain ⟨eC, hlastC, htermC⟩ := lastLogTerm_eq_last hCne (hbd L_cand hblC)
  have heC_mem : eC ∈ L_cand := by
    have ⟨m, hm⟩ : ∃ m, L_cand.length = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h0 => hCne (List.eq_nil_of_length_eq_zero h0))
    rw [hm] at hlastC
    simp only [logEntryAt] at hlastC
    have hlt : m < L_cand.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hlastC
    have := Option.some.inj hlastC
    rw [← this]
    exact List.getElem_mem hlt
  have hC_term_lt : eC.term < t := hC_lt eC heC_mem
  have htc_le_C : t_c ≤ eC.term := by
    rw [← htermC]
    rcases hge with hgt | ⟨heq, _⟩
    · exact UInt32.le_trans hv_le.1 (UInt32.le_of_lt hgt)
    · rw [heq]; exact hv_le.1
  by_cases hgt_tc : t_c < eC.term
  · exact hih eC.term hgt_tc hC_term_lt L_cand hblC ⟨L_cand.length, eC, hlastC, rfl⟩
  · have heq_tc : eC.term = t_c := by
      rw [UInt32.le_iff_toNat_le] at htc_le_C
      have hnlt : ¬(t_c.toNat < eC.term.toNat) := fun h => hgt_tc (UInt32.lt_iff_toNat_lt.mpr h)
      exact UInt32.toNat_inj.mp (by omega)
    obtain ⟨eV, hlastV, htermV⟩ := lastLogTerm_eq_last hVne (hbd L_v hblV)
    have hV_term_eq : eV.term = t_c := by
      rcases hge with hgt | ⟨heq, _⟩
      · rw [htermC, heq_tc] at hgt
        have := UInt32.lt_of_le_of_lt hv_le.1 hgt
        exact absurd (UInt32.lt_iff_toNat_lt.mp this) (Nat.lt_irrefl _)
      · rw [htermC, heq_tc] at heq
        rw [← htermV, ← heq]
    have hlen_le : L_v.length ≤ L_cand.length := by
      rcases hge with hgt | ⟨_, hlen⟩
      · rw [htermC, heq_tc] at hgt
        have := UInt32.lt_of_le_of_lt hv_le.1 hgt
        exact absurd (UInt32.lt_iff_toNat_lt.mp this) (Nat.lt_irrefl _)
      · exact hlen
    have htake := hsameTerm L_v L_cand L_v.length L_cand.length eV eC
      hblV hblC hlastV hlastC (hV_term_eq.trans heq_tc.symm) hlen_le
    exact logEntryAt_eq_of_take_eq hv_le.2.2 htake hV_has

-- ============================================================================
-- Layer 2: Handler lemmas for RequestVote, VoteReply, AppendReply, and commit
-- ============================================================================

private theorem applyCommitted_commit (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.commit = s.commit := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.commit = st.commit from
    this s [] (s.commit - s.applied).toNat
  intro st obs fuel
  induction fuel generalizing st obs with
  | zero => rfl
  | succ k ih =>
      unfold applyCommitted.go
      dsimp only
      split
      · rfl
      · split
        · rfl
        · exact ih _ _

private theorem applyCommitted_term (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.term = s.term := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.term = st.term from
    this s [] (s.commit - s.applied).toNat
  intro st obs fuel
  induction fuel generalizing st obs with
  | zero => rfl
  | succ k ih =>
      unfold applyCommitted.go
      dsimp only
      split
      · rfl
      · split
        · rfl
        · exact ih _ _

private theorem foldl_countReplicas_eq (n : Nat) (id : NodeId) (lastIdx : UInt64)
    (matched : Array UInt64) (idx : UInt64) :
    (List.range n).foldl
      (fun acc p =>
        let m := if p.toUInt8 == id then lastIdx else matched[p]!
        if m ≥ idx then acc + 1 else acc)
      0 =
    ((List.range n).filter (fun p =>
      decide ((if p.toUInt8 == id then lastIdx else matched[p]!) ≥ idx))).length := by
  suffices ∀ (l : List Nat) (init : Nat),
      l.foldl
        (fun acc p =>
          let m := if p.toUInt8 == id then lastIdx else matched[p]!
          if m ≥ idx then acc + 1 else acc)
        init =
      init + (l.filter (fun p =>
        decide ((if p.toUInt8 == id then lastIdx else matched[p]!) ≥ idx))).length by
    simpa using this (List.range n) 0
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      by_cases h : (if a.toUInt8 == id then lastIdx else matched[a]!) ≥ idx
      · simp only [h, ↓reduceIte, decide_true, List.length_cons, ih]; omega
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, ih]

/-- Specification of `computeNewCommit`: either `commit` is unchanged, or the returned index `c'`
    is `> s.commit`, `≤ lastLogIndex s.log`, has `termAt s.log c' = s.term`, and has a majority
    of replicas with `matched[p] ≥ c'` (or `p = cfg.id` with `lastLogIndex ≥ c'`). -/
theorem computeNewCommit_spec (cfg : Params) (s : NodeState) :
    let c' := computeNewCommit cfg s
    c' = s.commit
      ∨ (s.commit < c'
          ∧ c' ≤ lastLogIndex s.log
          ∧ termAt s.log c' = s.term
          ∧ ((List.range cfg.nodes.toNat).filter (fun p =>
              decide ((if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!) ≥ c'))).length
            ≥ majority cfg.nodes) := by
  unfold computeNewCommit
  dsimp only
  split
  · rename_i hgt
    have hgt' : s.commit < lastLogIndex s.log := hgt
    suffices ∀ (idx best : UInt64) (fuel : Nat),
        (best = s.commit ∨ (s.commit < best ∧ best ≤ lastLogIndex s.log ∧ termAt s.log best = s.term
          ∧ ((List.range cfg.nodes.toNat).filter (fun p =>
              decide ((if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!) ≥ best))).length
            ≥ majority cfg.nodes)) →
        s.commit < idx →
        idx.toNat + fuel ≤ (lastLogIndex s.log).toNat + 1 →
        let r := computeNewCommit.scan s (majority cfg.nodes)
          (fun idx => (List.range cfg.nodes.toNat).foldl
            (fun acc p =>
              let m := if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!
              if m ≥ idx then acc + 1 else acc) 0) idx best fuel
        r = s.commit ∨ (s.commit < r ∧ r ≤ lastLogIndex s.log ∧ termAt s.log r = s.term
          ∧ ((List.range cfg.nodes.toNat).filter (fun p =>
              decide ((if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!) ≥ r))).length
            ≥ majority cfg.nodes) by
      have hle_gt : s.commit ≤ lastLogIndex s.log := UInt64.le_of_lt hgt'
      have hsub : (lastLogIndex s.log - s.commit).toNat = (lastLogIndex s.log).toNat - s.commit.toNat :=
        UInt64.toNat_sub_of_le (lastLogIndex s.log) s.commit hle_gt
      have hlt_nat : s.commit.toNat < (lastLogIndex s.log).toNat := UInt64.lt_iff_toNat_lt.mp hgt'
      have hadd_nat : (s.commit + 1).toNat = s.commit.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hlt64 : (lastLogIndex s.log).toNat < UInt64.size := (lastLogIndex s.log).toFin.isLt
        rw [h1, Nat.mod_eq_of_lt (by change s.commit.toNat + 1 < UInt64.size; omega)]
      exact this (s.commit + 1) s.commit (lastLogIndex s.log - s.commit).toNat
        (Or.inl rfl)
        (UInt64.lt_iff_toNat_lt.mpr (by rw [hadd_nat]; omega))
        (by rw [hadd_nat, hsub]; omega)
    intro idx best fuel hbest hgt_idx hbd_fuel
    induction fuel generalizing idx best with
    | zero => exact hbest
    | succ k ih =>
        unfold computeNewCommit.scan
        dsimp only
        have hidx_le : idx ≤ lastLogIndex s.log := UInt64.le_iff_toNat_le.mpr (by omega)
        have hstep_best :
            let nb := if termAt s.log idx == s.term &&
                decide ((List.range cfg.nodes.toNat).foldl
                  (fun acc p =>
                    let m := if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!
                    if m ≥ idx then acc + 1 else acc) 0 ≥ majority cfg.nodes)
              then idx else best
            nb = s.commit ∨ (s.commit < nb ∧ nb ≤ lastLogIndex s.log ∧ termAt s.log nb = s.term
              ∧ ((List.range cfg.nodes.toNat).filter (fun p =>
                  decide ((if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!) ≥ nb))).length
                ≥ majority cfg.nodes) := by
          dsimp only
          by_cases hcond : (termAt s.log idx == s.term &&
              decide ((List.range cfg.nodes.toNat).foldl
                (fun acc p =>
                  let m := if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!
                  if m ≥ idx then acc + 1 else acc) 0 ≥ majority cfg.nodes)) = true
          · simp only [hcond, ↓reduceIte]
            have h2 : (List.range cfg.nodes.toNat).foldl
                (fun acc p =>
                  let m := if p.toUInt8 == cfg.id then lastLogIndex s.log else s.matched[p]!
                  if m ≥ idx then acc + 1 else acc) 0 ≥ majority cfg.nodes :=
              of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
            have h1 : termAt s.log idx = s.term :=
              eq_of_beq (Bool.and_eq_true _ _ |>.mp hcond).1
            rw [foldl_countReplicas_eq] at h2
            exact Or.inr ⟨hgt_idx, hidx_le, h1, h2⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact hbest
        cases k with
        | zero =>
            simpa [computeNewCommit.scan] using hstep_best
        | succ k' =>
            have hidx1_nat : (idx + 1).toNat = idx.toNat + 1 := by
              rw [UInt64.toNat_add]
              have h1 : (1 : UInt64).toNat = 1 := rfl
              have hlt64 : (lastLogIndex s.log).toNat < UInt64.size := (lastLogIndex s.log).toFin.isLt
              rw [h1, Nat.mod_eq_of_lt (by change idx.toNat + 1 < UInt64.size; omega)]
            have hnext_gt : s.commit < idx + 1 :=
              UInt64.lt_iff_toNat_lt.mpr (by
                have := UInt64.lt_iff_toNat_lt.mp hgt_idx; rw [hidx1_nat]; omega)
            exact ih (idx + 1) _ hstep_best hnext_gt (by rw [hidx1_nat]; omega)
  · exact Or.inl rfl

/-- If `handleOut` sends a `RequestVote`, it came from `timerElection` with `s.term + 1`,
    `lastLogIndex s.log`, `lastLogTerm s.log`, and `out.state.log = s.log`. -/
theorem handleOut_send_requestVote (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (dst : NodeId) (t : UInt32) (ci : UInt64) (ct : UInt32)
    (hmem : (dst, Message.requestVote t ci ct) ∈ (handleOut cfg s now rand inp).sends) :
    t = s.term + 1 ∧ s.term < t ∧ ci = lastLogIndex s.log ∧ ct = lastLogTerm s.log
      ∧ (handleOut cfg s now rand inp).state.role = .candidate
      ∧ (handleOut cfg s now rand inp).state.term = t
      ∧ (handleOut cfg s now rand inp).state.log = s.log := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem ⊢
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte] at hmem ⊢
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte] at hmem; simp at hmem
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          rw [List.mem_map] at hmem
          obtain ⟨p, _, heq⟩ := hmem
          simp only [Prod.mk.injEq, Message.requestVote.injEq] at heq
          obtain ⟨_, rfl, rfl, rfl⟩ := heq
          have hne : s.term ≠ 0xFFFFFFFF := fun h => by simp [h] at hskip
          have hlt32 : s.term.toNat < 2 ^ 32 := s.term.toFin.isLt
          have hneNat : s.term.toNat ≠ 0xFFFFFFFF := fun h => hne (UInt32.toNat_inj.mp h)
          have hlt : s.term < s.term + 1 := by
            rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
            have h1 : (1 : UInt32).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by show s.term.toNat + 1 < 2 ^ 32; omega)]
            omega
          exact ⟨rfl, hlt, rfl, rfl, trivial, rfl, trivial⟩
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hmem
        split at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
        · simp at hmem
  | request _ _ =>
      dsimp only at hmem
      split at hmem
      · simp at hmem
      · split at hmem
        · split at hmem <;> simp at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only at hmem
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem <;>
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp at hmem
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem; split at hmem <;> simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem; split at hmem <;> simp at hmem
      | voteReply _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
              · simp at hmem
      | appendEntries _ _ _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem <;> (split at hmem <;> simp at hmem)
      | appendReply _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem

/-- If `handleOut` sends a granted `VoteReply`, it came from a `RequestVote` with `isUpToDate = true`
    and `out.state.log = s.log`. -/
theorem handleOut_send_voteReply_true_uptodate (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (cand : NodeId) (t : UInt32)
    (hmem : (cand, Message.voteReply t true) ∈ (handleOut cfg s now rand inp).sends) :
    ∃ ci ct, inp = .msg cand (.requestVote t ci ct)
      ∧ isUpToDate ct ci (lastLogTerm s.log) (lastLogIndex s.log) = true
      ∧ (handleOut cfg s now rand inp).state.log = s.log := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem
      split at hmem
      · split at hmem
        · simp at hmem
        · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; cases heq
      · split at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
        · simp at hmem
  | request _ _ =>
      dsimp only at hmem
      split at hmem
      · simp at hmem
      · split at hmem
        · split at hmem <;> simp at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
  | msg fromNode m =>
      cases m with
      | requestVote term ci ct =>
          dsimp only at hmem ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem ⊢ <;>
          · split at hmem
            · simp at hmem
            · rename_i hnw
              simp only [hnw, Bool.false_eq_true, ↓reduceIte]
              split at hmem
              · simp at hmem
              · rename_i hnlt
                simp only [hnlt, ↓reduceIte]
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem ⊢
                  split at hmem
                  · rename_i hcan
                    simp only [List.mem_singleton] at hmem
                    cases hmem
                    simp only [Bool.and_eq_true] at hcan
                    exact ⟨ci, ct, rfl, hcan.2, by simp only [hcan]; rfl⟩
                  · simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem ⊢
                  split at hmem
                  · rename_i hcan
                    simp only [List.mem_singleton] at hmem
                    cases hmem
                    have hteq : term = s.term := by
                      have h1 : ¬(term.toNat < s.term.toNat) := fun h => hnlt (UInt32.lt_iff_toNat_lt.mpr h)
                      have h2 : ¬(s.term.toNat < term.toNat) := fun h => hgt (UInt32.lt_iff_toNat_lt.mpr h)
                      exact UInt32.toNat_inj.mp (by omega)
                    simp only [Bool.and_eq_true] at hcan
                    exact ⟨ci, ct, by rw [hteq], hcan.2, by simp only [hcan]; rfl⟩
                  · simp at hmem
      | voteReply _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
              · simp at hmem
      | appendEntries _ _ _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem <;> (split at hmem <;> simp at hmem)
      | appendReply _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem

/-- If `handleOut` sends a successful `AppendReply`, it came from an `AppendEntries` in term `t`
    with matching `prevIndex`/`prevTerm`, `matchIdx = prevIndex + entries.length`, and
    `out.state.log = (mergeEntries s.log prevIndex entries).1`. -/
theorem handleOut_send_appendReply_true (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (dst : NodeId) (t : UInt32) (matchIdx sentAt : UInt64)
    (hmem : (dst, Message.appendReply t true matchIdx sentAt) ∈ (handleOut cfg s now rand inp).sends) :
    ∃ prevIdx prevTerm lc entries,
      inp = .msg dst (.appendEntries t prevIdx prevTerm lc sentAt entries)
      ∧ (prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm)
      ∧ matchIdx = prevIdx + entries.length.toUInt64
      ∧ (handleOut cfg s now rand inp).state.log = (mergeEntries s.log prevIdx entries).1
      ∧ (handleOut cfg s now rand inp).state.term = t := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem
      split at hmem
      · split at hmem
        · simp at hmem
        · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; cases heq
      · split at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
        · simp at hmem
  | request _ _ =>
      dsimp only at hmem
      split at hmem
      · simp at hmem
      · split at hmem
        · split at hmem <;> simp at hmem
        · split at hmem
          · simp at hmem
          · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only at hmem
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem <;>
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp at hmem
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem; split at hmem <;> simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem; split at hmem <;> simp at hmem
      | voteReply _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; unfold buildAppendEntries at heq; simp at heq
              · simp at hmem
      | appendEntries term prevIdx prevTerm lc sa entries =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · rename_i hnlt
            simp only [hnlt, ↓reduceIte]
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem ⊢
              split at hmem
              · simp at hmem
              · rename_i hpok
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                obtain ⟨rfl, hmsg⟩ := hmem
                cases hmsg
                have hprev : prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm := by
                  have h1 : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm) = true := by
                    cases h : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm)
                    · simp [h] at hpok
                    · rfl
                  simp only [Bool.or_eq_true, beq_iff_eq] at h1
                  exact h1
                refine ⟨prevIdx, prevTerm, lc, entries, by rw [applyCommitted_term], hprev, rfl, ?_, ?_⟩
                · simp only [hpok, Bool.false_eq_true, ↓reduceIte]; exact applyCommitted_log _ false
                · simp only [hpok, Bool.false_eq_true, ↓reduceIte]
            · simp only [hgt, ↓reduceIte] at hmem ⊢
              split at hmem
              · simp at hmem
              · rename_i hpok
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                obtain ⟨rfl, hmsg⟩ := hmem
                cases hmsg
                have hprev : prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm := by
                  have h1 : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm) = true := by
                    cases h : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm)
                    · simp [h] at hpok
                    · rfl
                  simp only [Bool.or_eq_true, beq_iff_eq] at h1
                  exact h1
                have hteq_s : term = s.term := by
                  have h1 : ¬(term.toNat < s.term.toNat) := fun h => hnlt (UInt32.lt_iff_toNat_lt.mpr h)
                  have h2 : ¬(s.term.toNat < term.toNat) := fun h => hgt (UInt32.lt_iff_toNat_lt.mpr h)
                  exact UInt32.toNat_inj.mp (by omega)
                refine ⟨prevIdx, prevTerm, lc, entries, by rw [applyCommitted_term, hteq_s], hprev, rfl, ?_, ?_⟩
                · simp only [hpok, Bool.false_eq_true, ↓reduceIte]; exact applyCommitted_log _ false
                · simp only [hpok, Bool.false_eq_true, ↓reduceIte]
      | appendReply _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem
            · simp at hmem
            · split at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem
              · dsimp only at hmem; split at hmem <;> simp [buildAppendEntries] at hmem

/-- `applyCommitted` preserves `matched`. -/
theorem applyCommitted_matched (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.matched = s.matched := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.matched = st.matched from this s [] _
  intro st obs fuel
  induction fuel generalizing st obs with
  | zero => rfl
  | succ k ih =>
      unfold applyCommitted.go
      dsimp only
      split
      · rfl
      · cases logAt st.log (st.applied + 1) with
        | none => rfl
        | some e => exact ih _ _

/-- `applyCommitted` preserves `role`. -/
theorem applyCommitted_role (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.role = s.role := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.role = st.role from this s [] _
  intro st obs fuel
  induction fuel generalizing st obs with
  | zero => rfl
  | succ k ih =>
      unfold applyCommitted.go
      dsimp only
      split
      · rfl
      · cases logAt st.log (st.applied + 1) with
        | none => rfl
        | some e => exact ih _ _

private theorem buildAppendEntries_full_spec (st : NodeState) (now : UInt64) (p : NodeId)
    {t : UInt32} {prevIdx : UInt64} {prevTerm : UInt32} {lc sa : UInt64} {entries : List LogEntry}
    (heq : buildAppendEntries st now p = .appendEntries t prevIdx prevTerm lc sa entries) :
    t = st.term
      ∧ lc = st.commit
      ∧ (prevIdx = 0
          ∨ (prevIdx.toNat ≤ st.log.length ∧ (logAt st.log prevIdx).map (·.term) = some prevTerm)
          ∨ (prevIdx.toNat > st.log.length ∧ prevTerm = 0))
      ∧ (∀ off e, entries[off]? = some e → st.log[prevIdx.toNat + off]? = some e) := by
  unfold buildAppendEntries at heq
  injection heq with ht hpi hpt hlc hsa hent
  refine ⟨ht.symm, hlc.symm, ?_, ?_⟩
  · subst hpi hpt
    generalize st.nextIdx[p.toNat]! = ni
    by_cases hni : ni > 0
    · simp only [hni, ↓reduceIte]
      by_cases hzero : ni - 1 = 0
      · exact Or.inl hzero
      · by_cases hle : (ni - 1).toNat ≤ st.log.length
        · right; left
          refine ⟨hle, ?_⟩
          have hpos : 0 < (ni - 1).toNat := by
            cases h : (ni - 1).toNat with
            | zero => exact absurd (UInt64.toNat_inj.mp h) hzero
            | succ _ => exact Nat.succ_pos _
          have hlt : (ni - 1).toNat - 1 < st.log.length := by omega
          have hne0 : ((ni - 1) == 0) = false := beq_false_of_ne hzero
          have hsub : ((ni - 1) - 1).toNat = (ni - 1).toNat - 1 := by
            rw [UInt64.toNat_sub_of_le (ni - 1) 1 (by rw [UInt64.le_iff_toNat_le]; exact hpos)]
            rfl
          simp only [termAt, logAt, hne0, Bool.false_eq_true, ↓reduceIte, hsub]
          rw [List.getElem?_eq_getElem hlt]
          rfl
        · right; right
          refine ⟨by omega, ?_⟩
          have hpos : 0 < (ni - 1).toNat := by omega
          have hne0 : ((ni - 1) == 0) = false := beq_false_of_ne hzero
          have hsub : ((ni - 1) - 1).toNat = (ni - 1).toNat - 1 := by
            rw [UInt64.toNat_sub_of_le (ni - 1) 1 (by rw [UInt64.le_iff_toNat_le]; exact hpos)]
            rfl
          simp only [termAt, logAt, hne0, Bool.false_eq_true, ↓reduceIte, hsub]
          rw [List.getElem?_eq_none (by omega)]
    · simp only [hni, ↓reduceIte]; exact Or.inl trivial
  · intro off e hoff
    subst hpi hent
    generalize st.nextIdx[p.toNat]! = ni at hoff ⊢
    by_cases hni : ni > 0
    · simp only [hni, ↓reduceIte] at hoff ⊢
      by_cases hoffLt : off < maxEntries
      · rw [List.getElem?_take_of_lt hoffLt, List.getElem?_drop] at hoff
        exact hoff
      · rw [List.getElem?_eq_none (by simp; omega)] at hoff; cases hoff
    · simp only [hni, ↓reduceIte] at hoff ⊢
      by_cases hoffLt : off < maxEntries
      · rw [List.getElem?_take_of_lt hoffLt, List.getElem?_drop] at hoff
        simpa using hoff
      · rw [List.getElem?_eq_none (by simp; omega)] at hoff; cases hoff

/-- Full characterization of any `AppendEntries` emitted by `handleOut`. -/
theorem handleOut_send_appendEntries_full (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input) (dst : NodeId) (t : UInt32) (prevIdx : UInt64)
    (prevTerm : UInt32) (lc sa : UInt64) (entries : List LogEntry)
    (hmem : (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
      (handleOut cfg s now rand inp).sends) :
    let out := handleOut cfg s now rand inp
    out.state.role = .leader
      ∧ t = out.state.term
      ∧ lc = out.state.commit
      ∧ (prevIdx = 0
          ∨ (prevIdx.toNat ≤ out.state.log.length ∧ (logAt out.state.log prevIdx).map (·.term) = some prevTerm)
          ∨ (prevIdx.toNat > out.state.log.length ∧ prevTerm = 0))
      ∧ (∀ off e, entries[off]? = some e → out.state.log[prevIdx.toNat + off]? = some e) := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem ⊢
      split at hmem
      · rename_i hte; simp only [hte, ↓reduceIte]
        split at hmem
        · simp at hmem
        · simp only [List.mem_map] at hmem; obtain ⟨_, _, heq⟩ := hmem; cases heq
      · rename_i hnte; simp only [hnte, Bool.false_eq_true, ↓reduceIte]
        split at hmem
        · rename_i hhb; simp only [hhb, ↓reduceIte]
          split at hmem
          · simp at hmem
          · rename_i hnl
            simp only [hnl, Bool.false_eq_true, ↓reduceIte]
            have hle : s.role = .leader := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨p, _, _, hm⟩ := hmem
            exact ⟨hle, buildAppendEntries_full_spec s now p hm⟩
        · simp at hmem
  | request _ arg =>
      dsimp only at hmem ⊢
      split at hmem
      · simp at hmem
      · rename_i hnl
        simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        have hle : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        split at hmem
        · split at hmem <;> simp at hmem
        · rename_i hnr; simp only [hnr, Bool.false_eq_true, ↓reduceIte]
          split at hmem
          · simp at hmem
          · rename_i hcap; simp only [hcap, ↓reduceIte]
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨p, _, _, hm⟩ := hmem
            exact ⟨hle, buildAppendEntries_full_spec _ now p hm⟩
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only at hmem
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem <;>
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp at hmem
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem; split at hmem <;> simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem; split at hmem <;> simp at hmem
      | voteReply term granted =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · rename_i hngt; simp only [hngt, ↓reduceIte]
            split at hmem
            · simp at hmem
            · rename_i hnign; simp only [hnign, Bool.false_eq_true, ↓reduceIte]
              split at hmem
              · rename_i hmaj; simp only [hmaj, ↓reduceIte]
                simp only [List.mem_map, Prod.mk.injEq] at hmem
                obtain ⟨p, _, _, hm⟩ := hmem
                exact ⟨trivial, buildAppendEntries_full_spec _ now p hm⟩
              · simp at hmem
      | appendEntries _ _ _ _ _ _ =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · split at hmem <;> (split at hmem <;> simp at hmem)
      | appendReply term ok matchIdx sentAt =>
          dsimp only at hmem ⊢
          split at hmem
          · simp at hmem
          · rename_i hngt; simp only [hngt, ↓reduceIte]
            split at hmem
            · simp at hmem
            · rename_i hnign; simp only [hnign, Bool.false_eq_true, ↓reduceIte]
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hnign
                exact hnign.1
              split at hmem
              · rename_i hok; simp only [hok, ↓reduceIte] at hmem ⊢
                have hspec : ∀ (p : Prop) [Decidable p] (st : NodeState),
                    (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
                      (if p then [(fromNode, buildAppendEntries st now fromNode)] else []) →
                    st.role = .leader →
                    st.role = .leader
                      ∧ t = st.term
                      ∧ lc = st.commit
                      ∧ (prevIdx = 0
                          ∨ (prevIdx.toNat ≤ st.log.length ∧ (logAt st.log prevIdx).map (·.term) = some prevTerm)
                          ∨ (prevIdx.toNat > st.log.length ∧ prevTerm = 0))
                      ∧ (∀ off e, entries[off]? = some e → st.log[prevIdx.toNat + off]? = some e) := by
                  intro p _ st hm' hstR
                  by_cases hp : p
                  · simp only [hp, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm'
                    exact ⟨hstR, buildAppendEntries_full_spec st now fromNode hm'.2.symm⟩
                  · simp only [hp, ↓reduceIte, List.not_mem_nil] at hm'
                exact hspec _ _ hmem (by rw [applyCommitted_role]; exact hle)
              · rename_i hnok; simp only [hnok, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
                have hspec : ∀ (p : Prop) [Decidable p] (st : NodeState),
                    (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
                      (if p then [(fromNode, buildAppendEntries st now fromNode)] else []) →
                    st.role = .leader → st.term = s.term → st.commit = s.commit → st.log = s.log →
                    s.role = .leader
                      ∧ t = s.term
                      ∧ lc = s.commit
                      ∧ (prevIdx = 0
                          ∨ (prevIdx.toNat ≤ s.log.length ∧ (logAt s.log prevIdx).map (·.term) = some prevTerm)
                          ∨ (prevIdx.toNat > s.log.length ∧ prevTerm = 0))
                      ∧ (∀ off e, entries[off]? = some e → s.log[prevIdx.toNat + off]? = some e) := by
                  intro p _ st hm' hstR hstT hstC hstL
                  rw [← hstT, ← hstC, ← hstL]
                  by_cases hp : p
                  · simp only [hp, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm'
                    exact ⟨hle, buildAppendEntries_full_spec st now fromNode hm'.2.symm⟩
                  · simp only [hp, ↓reduceIte, List.not_mem_nil] at hm'
                exact hspec _ _ hmem hle rfl rfl rfl

/-- `mergeEntries` preserves any prefix `take k` of `log` (including across every WAL prefix `take m`)
    whenever `k ≤ log.length` and `log` agrees with `L_src` on `min k L_src.length`. -/
theorem mergeEntries_preserves_prefix
    (log L_src : List LogEntry) (prevIndex : UInt64) (incoming : List LogEntry) (k : Nat)
    (hbound : prevIndex.toNat + incoming.length + 1 < UInt64.size)
    (hprev : prevIndex.toNat ≤ L_src.length)
    (hinc : ∀ off e, incoming[off]? = some e → L_src[prevIndex.toNat + off]? = some e)
    (hk_len : k ≤ log.length)
    (hk_eq : log.take (min k L_src.length) = L_src.take (min k L_src.length)) :
    let res := mergeEntries log prevIndex incoming
    res.1.take k = log.take k
      ∧ (∀ (p : Persistent) (m : Nat), p.log = log →
          ((applyWalRecords p (res.2.1.take m)).log).take k = log.take k) := by
  have hfold_append : ∀ (f : UInt64 → LogEntry → Observation) (rem : List LogEntry)
      (accLog : List LogEntry) (accW : List WalRecord) (accO : List Observation),
      k ≤ accLog.length →
      accLog.take k = log.take k →
      (∀ (p : Persistent) (m : Nat), p.log = log →
        ((applyWalRecords p (accW.reverse.take m)).log).take k = log.take k) →
      (∀ p : Persistent, p.log = log → (applyWalRecords p accW.reverse).log = accLog) →
      let r := rem.foldl (fun (al, aw, ao) ent =>
        let ni := (al.length + 1).toUInt64
        (al ++ [ent], WalRecord.append ni ent :: aw, f ni ent :: ao)) (accLog, accW, accO)
      r.1.take k = log.take k
        ∧ (∀ (p : Persistent) (m : Nat), p.log = log →
            ((applyWalRecords p (r.2.1.reverse.take m)).log).take k = log.take k) := by
    intro f rem
    induction rem with
    | nil =>
        intro accLog accW accO _ htk hpref _
        exact ⟨htk, hpref⟩
    | cons e rest ih =>
        intro accLog accW accO hlen htk hpref hfull
        simp only [List.foldl_cons]
        apply ih (accLog ++ [e]) (WalRecord.append (accLog.length + 1).toUInt64 e :: accW) _
        · simp; omega
        · rw [List.take_append_of_le_length hlen, htk]
        · intro p m hp
          simp only [List.reverse_cons]
          by_cases hm : m ≤ accW.reverse.length
          · rw [List.take_append_of_le_length hm]
            exact hpref p m hp
          · have hge : accW.reverse.length + 1 ≤ m := by omega
            have htkAll : (accW.reverse ++ [WalRecord.append (accLog.length + 1).toUInt64 e]).take m =
                accW.reverse ++ [WalRecord.append (accLog.length + 1).toUInt64 e] := by
              have hlenW : (accW.reverse ++ [WalRecord.append (accLog.length + 1).toUInt64 e]).length ≤ m := by
                rw [List.length_append, List.length_singleton]; omega
              exact List.take_of_length_le hlenW
            rw [htkAll]
            simp only [applyWalRecords, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hf := hfull p hp
            unfold applyWalRecords at hf
            rw [applyWalRecord, hf, List.take_append_of_le_length hlen, htk]
        · intro p hp
          simp only [List.reverse_cons, applyWalRecords, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hf := hfull p hp
          unfold applyWalRecords at hf
          rw [applyWalRecord, hf]
  unfold mergeEntries
  suffices ∀ (rem : List LogEntry) (curLog : List LogEntry) (idx : UInt64)
      (walRev : List WalRecord) (obsRev : List Observation) (didAppend : Bool),
      1 ≤ idx.toNat →
      idx.toNat - 1 + rem.length + 1 < UInt64.size →
      idx.toNat - 1 ≤ L_src.length →
      k ≤ curLog.length →
      curLog.take k = log.take k →
      (∀ off e, rem[off]? = some e → L_src[idx.toNat - 1 + off]? = some e) →
      (walRev = [] ∧ curLog = log ∨ curLog.length < idx.toNat) →
      (∀ p : Persistent, p.log = log → (applyWalRecords p walRev.reverse).log = curLog) →
      (∀ (p : Persistent) (m : Nat), p.log = log →
        ((applyWalRecords p (walRev.reverse.take m)).log).take k = log.take k) →
      let res := mergeEntries.go curLog idx rem walRev obsRev didAppend
      res.1.take k = log.take k
        ∧ (∀ (p : Persistent) (m : Nat), p.log = log →
            ((applyWalRecords p (res.2.1.take m)).log).take k = log.take k) by
    have hidx1 : (prevIndex + 1).toNat = prevIndex.toNat + 1 := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by change prevIndex.toNat + 1 < UInt64.size; omega)]
    have hsub : (prevIndex + 1).toNat - 1 = prevIndex.toNat := by omega
    exact this incoming log (prevIndex + 1) [] [] false
      (by omega) (by rw [hsub]; exact hbound) (by rw [hsub]; exact hprev)
      hk_len rfl (by rw [hsub]; exact hinc) (Or.inl ⟨rfl, rfl⟩)
      (fun p hp => by simp [applyWalRecords, hp])
      (fun p m hp => by simp [applyWalRecords, hp])
  intro rem
  induction rem with
  | nil =>
      intro curLog idx walRev obsRev didAppend _ _ _ _ htk _ _ _ hpref
      exact ⟨htk, hpref⟩
  | cons e rest ih =>
      intro curLog idx walRev obsRev didAppend hidx1 hbd hleSrc hlen htk hrem hshape hfull hpref
      have hsrc_e : L_src[idx.toNat - 1]? = some e := by simpa using hrem 0 e rfl
      have hsrc_lt : idx.toNat - 1 < L_src.length := getElem?_some_lt hsrc_e
      have hidx_succ : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by simp at hbd; change idx.toNat + 1 < UInt64.size; omega)]
      have hidx_sub : (idx - 1).toNat = idx.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le idx 1 (by rw [UInt64.le_iff_toNat_le]; exact hidx1)]
        rfl
      unfold mergeEntries.go
      dsimp only
      rw [logAt_eq_logEntryAt]
      cases hlook : logEntryAt curLog idx.toNat with
      | some existing =>
          have hcur_len : idx.toNat ≤ curLog.length := (logEntryAt_some_le_length hlook).2
          have hwalNil : walRev = [] ∧ curLog = log := by
            rcases hshape with h | hlenEq
            · exact h
            · omega
          obtain ⟨rfl, rfl⟩ := hwalNil
          by_cases hteq : (existing.term == e.term) = true
          · simp only [hteq, ↓reduceIte]
            exact ih curLog (idx + 1) [] obsRev didAppend
              (by omega)
              (by rw [hidx_succ]; simp at hbd ⊢; omega)
              (by rw [hidx_succ]; omega)
              hlen htk
              (fun off e' hoff => by
                rw [hidx_succ]
                have hstep := hrem (off + 1) e' (by simpa using hoff)
                have heqIdx : idx.toNat - 1 + (off + 1) = idx.toNat + off := by omega
                rw [heqIdx] at hstep; simpa using hstep)
              (Or.inl ⟨rfl, rfl⟩) hfull hpref
          · simp only [hteq, Bool.false_eq_true, ↓reduceIte]
            -- Conflict cannot occur at `idx.toNat ≤ k` because `log` and `L_src` agree on `min k L_src.length`!
            have hk_lt_idx : k < idx.toNat := by
              apply Classical.byContradiction
              intro hnot
              have hleMin : idx.toNat ≤ min k L_src.length := by omega
              have hpos : 0 < idx.toNat := by omega
              have hltMin : idx.toNat - 1 < min k L_src.length := by omega
              have hlog_get : curLog[idx.toNat - 1]? = some existing := by
                cases hix : idx.toNat with
                | zero => omega
                | succ m =>
                    rw [hix] at hlook
                    simpa [logEntryAt] using hlook
              have heq_e : curLog[idx.toNat - 1]? = L_src[idx.toNat - 1]? := by
                have h1 := congrArg (fun l => l[idx.toNat - 1]?) hk_eq
                rw [List.getElem?_take_of_lt hltMin, List.getElem?_take_of_lt hltMin] at h1
                exact h1
              rw [hlog_get, hsrc_e] at heq_e
              have : existing = e := Option.some.inj heq_e
              subst this
              exact hteq (beq_self_eq_true _)
            have hk_le_sub : k ≤ (idx - 1).toNat := by rw [hidx_sub]; omega
            apply hfold_append (fun ni ent => obsEntryAppended ent.term ni (entryDigest ent))
              (e :: rest) (curLog.take (idx - 1).toNat) [WalRecord.truncate idx] _
            · rw [List.length_take]; omega
            · rw [List.take_take, Nat.min_eq_left hk_le_sub]
            · intro p m hp
              cases m with
              | zero => simp [applyWalRecords, hp]
              | succ m' =>
                  have hne0 : (idx == 0) = false := beq_false_of_ne (by
                    intro h0; rw [h0] at hidx1; exact absurd hidx1 (by decide))
                  simp [applyWalRecords, applyWalRecord, hp, hne0, List.take_take,
                    Nat.min_eq_left hk_le_sub]
            · intro p hp
              have hne0 : (idx == 0) = false := beq_false_of_ne (by
                intro h0; rw [h0] at hidx1; exact absurd hidx1 (by decide))
              simp [applyWalRecords, applyWalRecord, hp, hne0]
      | none =>
          have hcur_le : curLog.length < idx.toNat := by
            apply Classical.byContradiction
            intro hnot
            have hle : idx.toNat ≤ curLog.length := by omega
            have hlt : idx.toNat - 1 < curLog.length := by omega
            cases hix : idx.toNat with
            | zero => omega
            | succ m =>
                rw [hix] at hlook hlt
                simp only [logEntryAt, Nat.add_sub_cancel] at hlook hlt
                rw [List.getElem?_eq_getElem hlt] at hlook
                cases hlook
          exact ih (curLog ++ [e]) (idx + 1) (WalRecord.append idx e :: walRev) _ true
            (by omega)
            (by rw [hidx_succ]; simp at hbd ⊢; omega)
            (by rw [hidx_succ]; omega)
            (by simp; omega)
            (by rw [List.take_append_of_le_length hlen, htk])
            (fun off e' hoff => by
              rw [hidx_succ]
              have hstep := hrem (off + 1) e' (by simpa using hoff)
              have heqIdx : idx.toNat - 1 + (off + 1) = idx.toNat + off := by omega
              rw [heqIdx] at hstep; simpa using hstep)
            (Or.inr (by rw [hidx_succ]; simp; omega))
            (fun p hp => by
              simp only [List.reverse_cons, applyWalRecords, List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hf := hfull p hp
              unfold applyWalRecords at hf
              rw [applyWalRecord, hf])
            (fun p m hp => by
              simp only [List.reverse_cons]
              by_cases hm : m ≤ walRev.reverse.length
              · rw [List.take_append_of_le_length hm]
                exact hpref p m hp
              · have htkAll : (walRev.reverse ++ [WalRecord.append idx e]).take m =
                    walRev.reverse ++ [WalRecord.append idx e] := by
                  have hlenW : (walRev.reverse ++ [WalRecord.append idx e]).length ≤ m := by
                    rw [List.length_append, List.length_singleton]; omega
                  exact List.take_of_length_le hlenW
                rw [htkAll]
                simp only [applyWalRecords, List.foldl_append, List.foldl_cons, List.foldl_nil]
                have hf := hfull p hp
                unfold applyWalRecords at hf
                rw [applyWalRecord, hf, List.take_append_of_le_length hlen, htk])

/-- Companion to `mergeEntries_spec`: the merged log always matches `L_src` on `take (prevIndex + incoming.length)`. -/
theorem mergeEntries_take_match
    (blessed : List LogEntry → Prop)
    (hmatch : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
      ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
        e₁.term = e₂.term → L₁.take k = L₂.take k)
    (log L_src : List LogEntry) (hblLog : blessed log) (hblSrc : blessed L_src)
    (prevIndex : UInt64) (incoming : List LogEntry)
    (hbound : prevIndex.toNat + incoming.length + 1 < UInt64.size)
    (hprev : log.take prevIndex.toNat = L_src.take prevIndex.toNat ∧ prevIndex.toNat ≤ L_src.length)
    (hinc : ∀ off e, incoming[off]? = some e → L_src[prevIndex.toNat + off]? = some e) :
    (mergeEntries log prevIndex incoming).1.take (prevIndex.toNat + incoming.length) =
      L_src.take (prevIndex.toNat + incoming.length)
    ∧ prevIndex.toNat + incoming.length ≤ (mergeEntries log prevIndex incoming).1.length := by
  unfold mergeEntries
  suffices ∀ (rem : List LogEntry) (curLog : List LogEntry) (idx : UInt64)
      (walRev : List WalRecord) (obsRev : List Observation) (didAppend : Bool),
      1 ≤ idx.toNat →
      idx.toNat - 1 + rem.length + 1 < UInt64.size →
      idx.toNat - 1 ≤ L_src.length →
      blessed curLog →
      curLog.take (idx.toNat - 1) = L_src.take (idx.toNat - 1) →
      idx.toNat - 1 ≤ curLog.length →
      (∀ off e, rem[off]? = some e → L_src[idx.toNat - 1 + off]? = some e) →
      let res := mergeEntries.go curLog idx rem walRev obsRev didAppend
      res.1.take (idx.toNat - 1 + rem.length) = L_src.take (idx.toNat - 1 + rem.length)
        ∧ idx.toNat - 1 + rem.length ≤ res.1.length by
    have hidx1 : (prevIndex + 1).toNat = prevIndex.toNat + 1 := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by change prevIndex.toNat + 1 < UInt64.size; omega)]
    have hsub : (prevIndex + 1).toNat - 1 = prevIndex.toNat := by omega
    have hlogLen : prevIndex.toNat ≤ log.length := by
      have h1 := congrArg List.length hprev.1
      simp only [List.length_take] at h1
      omega
    have h := this incoming log (prevIndex + 1) [] [] false
      (by omega) (by rw [hsub]; exact hbound) (by rw [hsub]; exact hprev.2)
      hblLog (by rw [hsub]; exact hprev.1) (by rw [hsub]; exact hlogLen)
      (by rw [hsub]; exact hinc)
    rw [hsub] at h
    exact h
  intro rem
  induction rem with
  | nil =>
      intro curLog idx _ _ _ _ _ _ _ htake hclen _
      simp only [mergeEntries.go, List.length_nil, Nat.add_zero]
      exact ⟨htake, hclen⟩
  | cons e rest ih =>
      intro curLog idx walRev obsRev didAppend hidx1 hbd hleSrc hblCur htake hclen hrem
      have hsrc_e : L_src[idx.toNat - 1]? = some e := by simpa using hrem 0 e rfl
      have hsrc_lt : idx.toNat - 1 < L_src.length := getElem?_some_lt hsrc_e
      have hidx_succ : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by simp at hbd; change idx.toNat + 1 < UInt64.size; omega)]
      have hidx_sub : (idx - 1).toNat = idx.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le idx 1 (by rw [UInt64.le_iff_toNat_le]; exact hidx1)]
        rfl
      have hrem_append : ∀ (l : List LogEntry) (pos : Nat),
          pos ≤ L_src.length →
          (∀ off x, l[off]? = some x → L_src[pos + off]? = some x) →
          L_src.take pos ++ l = L_src.take (pos + l.length) ∧ pos + l.length ≤ L_src.length := by
        intro l
        induction l with
        | nil => intro pos hpos _; exact ⟨by simp, by simpa using hpos⟩
        | cons x xs ihL =>
            intro pos hpos hx
            have hx0 : L_src[pos]? = some x := by simpa using hx 0 x rfl
            have hposLt : pos < L_src.length := getElem?_some_lt hx0
            have hstep := ihL (pos + 1) (by omega) (fun off y hy => by
              have := hx (off + 1) y (by simpa using hy)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
            have htkS : L_src.take (pos + 1) = L_src.take pos ++ [x] := by
              rw [List.take_add_one, hx0]; simp
            rw [htkS, List.append_assoc, List.singleton_append] at hstep
            exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1,
              by simp; omega⟩
      have hfold_log : ∀ (f : UInt64 → LogEntry → Observation) (l : List LogEntry)
          (al : List LogEntry) (aw : List WalRecord) (ao : List Observation),
          (l.foldl (fun (al, aw, ao) ent =>
            let ni := (al.length + 1).toUInt64
            (al ++ [ent], WalRecord.append ni ent :: aw, f ni ent :: ao)) (al, aw, ao)).1 = al ++ l := by
        intro f l
        induction l with
        | nil => intro al aw ao; simp
        | cons x xs ihF =>
            intro al aw ao
            simp only [List.foldl_cons]
            rw [ihF (al ++ [x]), List.append_assoc]; rfl
      unfold mergeEntries.go
      dsimp only
      rw [logAt_eq_logEntryAt]
      cases hlook : logEntryAt curLog idx.toNat with
      | some existing =>
          have hcur_len : idx.toNat ≤ curLog.length := (logEntryAt_some_le_length hlook).2
          by_cases hteq : (existing.term == e.term) = true
          · simp only [hteq, ↓reduceIte]
            have hteq' : existing.term = e.term := eq_of_beq hteq
            have hsrc_entry : logEntryAt L_src idx.toNat = some e := by
              cases hix : idx.toNat with
              | zero => omega
              | succ m => rw [hix] at hsrc_e; simpa [logEntryAt] using hsrc_e
            have htake_next : curLog.take idx.toNat = L_src.take idx.toNat :=
              hmatch curLog L_src hblCur hblSrc idx.toNat existing e hlook hsrc_entry hteq'
            have hres := ih curLog (idx + 1) walRev obsRev didAppend
              (by omega) (by rw [hidx_succ]; simp at hbd ⊢; omega) (by rw [hidx_succ]; omega)
              hblCur (by rw [hidx_succ]; simpa using htake_next) (by rw [hidx_succ]; simpa using hcur_len)
              (fun off e' hoff => by
                rw [hidx_succ]
                have hstep := hrem (off + 1) e' (by simpa using hoff)
                have heqIdx : idx.toNat - 1 + (off + 1) = idx.toNat + off := by omega
                rw [heqIdx] at hstep; simpa using hstep)
            have hlenEq : (idx + 1).toNat - 1 + rest.length = idx.toNat - 1 + (e :: rest).length := by
              rw [hidx_succ]; simp; omega
            rw [hlenEq] at hres
            exact hres
          · simp only [hteq, Bool.false_eq_true, ↓reduceIte]
            have hfl := hfold_log (fun ni ent => obsEntryAppended ent.term ni (entryDigest ent))
              (e :: rest) (curLog.take (idx - 1).toNat) (WalRecord.truncate idx :: walRev)
              (obsLogTruncated idx :: obsRev)
            rw [hfl, hidx_sub, htake]
            have ⟨hfeq, hflen⟩ := hrem_append (e :: rest) (idx.toNat - 1) hleSrc hrem
            have htk_eq : (L_src.take (idx.toNat - 1) ++ (e :: rest)).take (idx.toNat - 1 + (e :: rest).length) =
                L_src.take (idx.toNat - 1 + (e :: rest).length) := by
              rw [hfeq, List.take_take, Nat.min_self]
            have hlen_ge : idx.toNat - 1 + (e :: rest).length ≤ (L_src.take (idx.toNat - 1) ++ (e :: rest)).length := by
              rw [hfeq, List.length_take]; omega
            exact ⟨htk_eq, hlen_ge⟩
      | none =>
          have hcur_eq : curLog.length = idx.toNat - 1 := by
            have hlt : curLog.length < idx.toNat := by
              apply Classical.byContradiction
              intro hnot
              have hle : idx.toNat ≤ curLog.length := by omega
              have hlt' : idx.toNat - 1 < curLog.length := by omega
              cases hix : idx.toNat with
              | zero => omega
              | succ m =>
                  rw [hix] at hlook hlt'
                  simp only [logEntryAt, Nat.add_sub_cancel] at hlook hlt'
                  rw [List.getElem?_eq_getElem hlt'] at hlook
                  cases hlook
            omega
          -- `curLog` has length `idx.toNat - 1`, so `curLog = L_src.take (idx.toNat - 1)`!
          -- Every remaining element in `e :: rest` will hit `none` and simply append!
          have hcur_take : curLog = L_src.take (idx.toNat - 1) := by
            rw [← htake, ← hcur_eq, List.take_length]
          have hgo_nil : ∀ (l : List LogEntry) (al : List LogEntry) (i64 : UInt64)
              (aw : List WalRecord) (ao : List Observation) (da : Bool),
              i64.toNat = al.length + 1 →
              al.length + l.length + 1 < UInt64.size →
              (mergeEntries.go al i64 l aw ao da).1 = al ++ l := by
            intro l
            induction l with
            | nil => intro al _ _ _ _ _ _; simp [mergeEntries.go]
            | cons x xs ihG =>
                intro al i64 aw ao da hi64 hbdG
                unfold mergeEntries.go
                dsimp only
                rw [logAt_eq_logEntryAt]
                have hnone : logEntryAt al i64.toNat = none := by
                  rw [hi64]; simp [logEntryAt]
                rw [hnone]
                have hi64_succ : (i64 + 1).toNat = (al ++ [x]).length + 1 := by
                  rw [UInt64.toNat_add, hi64]
                  have h1 : (1 : UInt64).toNat = 1 := rfl
                  rw [h1, Nat.mod_eq_of_lt (by simp at hbdG; change al.length + 1 + 1 < UInt64.size; omega)]
                  simp
                rw [ihG (al ++ [x]) (i64 + 1) _ _ true hi64_succ (by simp at hbdG ⊢; omega),
                  List.append_assoc]
                rfl
          have hgo_eq := hgo_nil rest (curLog ++ [e]) (idx + 1) (WalRecord.append idx e :: walRev)
            (obsEntryAppended e.term idx (entryDigest e) :: obsRev) true
            (by rw [hidx_succ]; simp; omega) (by simp at hbd ⊢; omega)
          rw [hgo_eq, List.append_assoc, List.singleton_append, hcur_take]
          have ⟨hfeq, hflen⟩ := hrem_append (e :: rest) (idx.toNat - 1) hleSrc hrem
          rw [hfeq, List.take_take, Nat.min_self, List.length_take]
          exact ⟨rfl, by omega⟩

-- ============================================================================
-- Layer 3: CompleteState Invariant & RAFT-3 (`leader_completeness`)
-- ============================================================================

/-- A majority of nodes in `{0, ..., n-1}` have recorded `rep t v k e`. -/
def HasQuorum (n : UInt8) (rep : UInt32 → NodeId → Nat → LogEntry → Prop)
    (t : UInt32) (k : Nat) (e : LogEntry) : Prop :=
  ∃ q : Nat → Bool,
    ((List.range n.toNat).filter q).length * 2 > n.toNat
    ∧ ∀ x, x < n.toNat → q x = true → rep t x.toUInt8 k e

/-- Inductive invariant for RAFT-3 (`leader_completeness`). -/
structure CompleteState (n : UInt8) (c : Cluster)
    (blessed : List LogEntry → Prop)
    (candLog : UInt32 → NodeId → List LogEntry → Prop)
    (electedLog : UInt32 → List LogEntry → Prop)
    (rep : UInt32 → NodeId → Nat → LogEntry → Prop) : Prop where
  -- Blessed log algebra
  hmatch : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
    ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
      e₁.term = e₂.term → L₁.take k = L₂.take k
  hpref : ∀ L m, blessed L → blessed (L.take m)
  hmono : ∀ L, blessed L → logTermsMono L
  hposTerm : ∀ L e, blessed L → e ∈ L → 1 ≤ e.term.toNat
  hsameTerm : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
    ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
      e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂)
  hleadPref : ∀ L k e lid, blessed L → logEntryAt L k = some e →
    (c.nodes lid).role = .leader → (c.nodes lid).term = e.term →
    k ≤ (c.nodes lid).log.length ∧ L.take k = (c.nodes lid).log.take k
  hnodes : ∀ i, blessed (c.nodes i).log ∧ (c.stable i).log = (c.nodes i).log
    ∧ (∀ e ∈ (c.nodes i).log, e.term ≤ (c.nodes i).term)
  hnoReCand : ∀ t i, c.elected t i →
    t ≤ (c.stable i).term ∧ ¬((c.nodes i).role = .candidate ∧ (c.nodes i).term = t)
  htermOrig : ∀ L k e, blessed L → logEntryAt L k = some e → ∃ lid, c.elected e.term lid
  hlenBd : ∀ L j e, blessed L → L[j]? = some e → maxLogEntries ≤ j → j - maxLogEntries ≤ e.term.toNat
  -- Elected leader initial logs and their relationship to blessed logs & current leaders
  helec_bl : ∀ t L, electedLog t L → blessed L
  helec_lt : ∀ t L, electedLog t L → ∀ e ∈ L, e.term < t
  helec_ex : ∀ t L, electedLog t L → ∃ lid, c.elected t lid
  helec_lead : ∀ lid, (c.nodes lid).role = .leader →
    ∃ L_init e_last,
      electedLog (c.nodes lid).term L_init
      ∧ L_init.length < (c.nodes lid).log.length
      ∧ (c.nodes lid).log.take L_init.length = L_init
      ∧ logEntryAt (c.nodes lid).log (c.nodes lid).log.length = some e_last
      ∧ e_last.term = (c.nodes lid).term
  hbl_elected : ∀ L m e', blessed L → logEntryAt L m = some e' →
    ∃ L_init, electedLog e'.term L_init ∧ L_init.length < m ∧ L.take L_init.length = L_init
  -- Candidate log & election quorum chain
  hcandLog_bl : ∀ t cand L, candLog t cand L → blessed L
  hcandLog_pos : ∀ t cand L, candLog t cand L → 1 ≤ t.toNat
  hcandLog_func : ∀ t cand L₁ L₂, candLog t cand L₁ → candLog t cand L₂ → L₁ = L₂
  hcandLog_term : ∀ t cand L, candLog t cand L → t ≤ (c.stable cand).term
  hcandLog_cur : ∀ cand, (c.nodes cand).role = .candidate →
    candLog (c.nodes cand).term cand (c.nodes cand).log
  hsentRV : ∀ cand dst t ci ct,
    c.sent { src := cand, dst, msg := .requestVote t ci ct } →
    ∃ L, candLog t cand L ∧ lastLogIndex L = ci ∧ lastLogTerm L = ct
  hsentVR : ∀ v cand t,
    c.sent { src := v, dst := cand, msg := .voteReply t true } →
    v.toNat < n.toNat ∧ t ≤ (c.stable v).term ∧ t ≤ (c.stable cand).term
    ∧ ∀ L_cand, candLog t cand L_cand →
        ∀ t_c k e, t_c < t → rep t_c v k e →
          (∃ L_v, blessed L_v ∧ logEntryAt L_v k = some e ∧ logGE L_cand L_v)
          ∨ (∃ t'' L'', t_c < t'' ∧ t'' ≤ t ∧ electedLog t'' L'' ∧ logEntryAt L'' k ≠ some e)
  hcandVotes : ∀ cand, (c.nodes cand).role = .candidate →
    ∀ b, b < 8 → bitSet (c.nodes cand).votes b.toUInt8 = true →
      b < n.toNat ∧ (c.nodes cand).term ≤ (c.stable b.toUInt8).term
      ∧ ∀ t_c k e, t_c < (c.nodes cand).term → rep t_c b.toUInt8 k e →
          (∃ L_v, blessed L_v ∧ logEntryAt L_v k = some e ∧ logGE (c.nodes cand).log L_v)
          ∨ (∃ t'' L'', t_c < t'' ∧ t'' ≤ (c.nodes cand).term ∧ electedLog t'' L'' ∧ logEntryAt L'' k ≠ some e)
  helec_quorum : ∀ t L_cand, electedLog t L_cand →
    ∃ p : Nat → Bool,
      ((List.range n.toNat).filter p).length * 2 > n.toNat
      ∧ ∀ x, x < n.toNat → p x = true →
          t ≤ (c.stable x.toUInt8).term
          ∧ ∀ t_c k e, t_c < t → rep t_c x.toUInt8 k e →
              (∃ L_v, blessed L_v ∧ logEntryAt L_v k = some e ∧ logGE L_cand L_v)
              ∨ (∃ t'' L'', t_c < t'' ∧ t'' < t ∧ electedLog t'' L'' ∧ logEntryAt L'' k ≠ some e)
  -- Replication, AppendEntries, AppendReply, matched, and commit
  hrep_term : ∀ t_c v k e, rep t_c v k e → t_c ≤ (c.stable v).term ∧ e.term = t_c
  hrep_persist : ∀ t_c v k e, rep t_c v k e →
    logEntryAt (c.nodes v).log k = some e
    ∨ (∃ t'' L'', t_c < t'' ∧ t'' ≤ (c.stable v).term ∧ electedLog t'' L'' ∧ logEntryAt L'' k ≠ some e)
  hlead_rep : ∀ lid k e, (c.nodes lid).role = .leader →
    logEntryAt (c.nodes lid).log k = some e → e.term = (c.nodes lid).term →
    rep (c.nodes lid).term lid k e
  hsentAE : ∀ src dst t prevIdx prevTerm lc sa entries,
    c.sent { src, dst, msg := .appendEntries t prevIdx prevTerm lc sa entries } →
    ∃ L_src L_init e_last,
      blessed L_src
      ∧ electedLog t L_init
      ∧ L_init.length < L_src.length
      ∧ L_src.take L_init.length = L_init
      ∧ logEntryAt L_src L_src.length = some e_last
      ∧ e_last.term = t
      ∧ (∀ e ∈ L_src, e.term ≤ t)
      ∧ (prevIdx = 0
          ∨ (prevIdx.toNat ≤ L_src.length ∧ (logAt L_src prevIdx).map (·.term) = some prevTerm)
          ∨ (prevIdx.toNat > L_src.length ∧ prevTerm = 0))
      ∧ (∀ off e, entries[off]? = some e → L_src[prevIdx.toNat + off]? = some e)
      ∧ (1 ≤ lc.toNat →
          ∃ k_c e_c L_c,
            blessed L_c ∧ lc.toNat ≤ k_c ∧ logEntryAt L_c k_c = some e_c
            ∧ e_c.term ≤ t ∧ L_src.take lc.toNat = L_c.take lc.toNat
            ∧ HasQuorum n rep e_c.term k_c e_c)
  hsentAR : ∀ v lid t matchIdx sentAt,
    c.sent { src := v, dst := lid, msg := .appendReply t true matchIdx sentAt } →
    (∃ L_src e_last, blessed L_src ∧ logEntryAt L_src L_src.length = some e_last
      ∧ e_last.term = t ∧ matchIdx.toNat ≤ L_src.length)
    ∧ ∀ L k e, blessed L → 1 ≤ k → k ≤ matchIdx.toNat →
        logEntryAt L k = some e → e.term = t → rep t v k e
  hmatched : ∀ lid, (c.nodes lid).role = .leader →
    (c.nodes lid).matched.size = 8
    ∧ ∀ p, p < n.toNat → p.toUInt8 ≠ lid →
        ((c.nodes lid).matched[p]!).toNat ≤ (c.nodes lid).log.length
        ∧ ∀ k e, 1 ≤ k → k ≤ ((c.nodes lid).matched[p]!).toNat →
            logEntryAt (c.nodes lid).log k = some e → e.term = (c.nodes lid).term →
            rep (c.nodes lid).term p.toUInt8 k e
  hcommit : ∀ i, 1 ≤ (c.nodes i).commit.toNat →
    ∃ k_c e_c L_c,
      blessed L_c
      ∧ (c.nodes i).commit.toNat ≤ k_c
      ∧ logEntryAt L_c k_c = some e_c
      ∧ e_c.term ≤ (c.nodes i).term
      ∧ (c.nodes i).log.take (c.nodes i).commit.toNat = L_c.take (c.nodes i).commit.toNat
      ∧ HasQuorum n rep e_c.term k_c e_c

/-- Existential wrapper for `CompleteState`. -/
def CompleteInv (n : UInt8) (c : Cluster) : Prop :=
  ∃ blessed candLog electedLog rep, CompleteState n c blessed candLog electedLog rep

/-- Core strong-induction theorem: from `CompleteState`, any quorum-replicated entry `(k_c, e_c)`
    from term `t_c = e_c.term` is present in `electedLog t L` for every term `t > t_c`. -/
theorem electedLog_preserves_quorum {n : UInt8} {c : Cluster}
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep) {t_c : UInt32} {k_c : Nat} {e_c : LogEntry}
    (hquorum : HasQuorum n rep t_c k_c e_c)
    (he_term : e_c.term = t_c) :
    ∀ t L, t_c < t → electedLog t L → logEntryAt L k_c = some e_c := by
  intro t
  suffices ∀ (tn : Nat) (t' : UInt32), t'.toNat = tn → t_c < t' →
      ∀ L, electedLog t' L → logEntryAt L k_c = some e_c from
    fun L hlt hel => this t.toNat t rfl hlt L hel
  intro tn
  induction tn using Nat.strongRecOn with
  | ind tn ih =>
      intro t' htn hlt L hel
      obtain ⟨q, hqMaj, hqRep⟩ := hquorum
      obtain ⟨p, hpMaj, hpVote⟩ := cs.helec_quorum t' L hel
      obtain ⟨x, hxlt, hpx, hqx⟩ := majority_intersection n.toNat p q hpMaj hqMaj
      have hrep_x := hqRep x hxlt hqx
      rcases (hpVote x hxlt hpx).2 t_c k_c e_c hlt hrep_x with
        ⟨L_v, hblV, hlv_k, hge⟩ | ⟨t'', L'', hlt1, hlt2, hel'', hne⟩
      · have hblL : blessed L := cs.helec_bl t' L hel
        have hbd : ∀ L₁, blessed L₁ → L₁.length < UInt64.size := fun L₁ h1 => by
          have hlen := blessed_length_lt cs.hlenBd h1
          unfold maxLogEntries at hlen
          change L₁.length < 2 ^ 64
          omega
        exact upToDate_preserves_committed
          (fun L₁ h1 => cs.hmono L₁ h1)
          hbd
          (fun L₁ L₂ m₁ m₂ e₁ e₂ h1 h2 he₁ he₂ hte hle => by
            have h := cs.hsameTerm L₁ L₂ h1 h2 m₁ m₂ e₁ e₂ he₁ he₂ hte
            rwa [Nat.min_eq_left hle] at h)
          he_term hblL hblV
          (cs.helec_lt t' L hel) hlv_k hge
          (fun t_mid hlt_mid1 hlt_mid2 L_mid hblM ⟨m, e', hm, het⟩ => by
            obtain ⟨L_init, hel_init, _, htake_init⟩ := cs.hbl_elected L_mid m e' hblM hm
            rw [het] at hel_init
            have hmid_lt_tn : t_mid.toNat < tn := by
              rw [← htn]; exact UInt32.lt_iff_toNat_lt.mp hlt_mid2
            have hinit_k := ih t_mid.toNat hmid_lt_tn t_mid rfl hlt_mid1 L_init hel_init
            have hk_le_init : k_c ≤ L_init.length := (logEntryAt_some_le_length hinit_k).2
            exact logEntryAt_eq_of_take_eq hk_le_init
              (by rw [List.take_length]; exact htake_init.symm) hinit_k)
      · have hlt2_nat : t''.toNat < tn := by
          rw [← htn]; exact UInt32.lt_iff_toNat_lt.mp hlt2
        exact absurd (ih t''.toNat hlt2_nat t'' rfl hlt1 L'' hel'') hne

/-- From `CompleteState`, any entry `e` at `1 ≤ k ≤ (c.nodes i).commit.toNat` is present at `k`
    in the log of any leader `lid` with `(c.nodes i).term ≤ (c.nodes lid).term`. -/
theorem leader_completeness_of_completeState {n : UInt8} {c : Cluster}
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep) (i lid : NodeId) (k : Nat) (e : LogEntry)
    (hk : 1 ≤ k) (hcomm : k ≤ (c.nodes i).commit.toNat)
    (hent : logEntryAt (c.nodes i).log k = some e)
    (hlid : (c.nodes lid).role = .leader)
    (hterm : (c.nodes i).term ≤ (c.nodes lid).term) :
    logEntryAt (c.nodes lid).log k = some e := by
  have hcomm_pos : 1 ≤ (c.nodes i).commit.toNat := Nat.le_trans hk hcomm
  obtain ⟨k_c, e_c, L_c, hblC, hcomm_le_kc, hlc_kc, hec_le_ti, htake_i, hquorum⟩ :=
    cs.hcommit i hcomm_pos
  have hec_le_lid : e_c.term ≤ (c.nodes lid).term := UInt32.le_trans hec_le_ti hterm
  -- Show `L_c.take k_c = (c.nodes lid).log.take k_c` and `k_c ≤ (c.nodes lid).log.length`
  have hmatch_kc : k_c ≤ (c.nodes lid).log.length ∧ L_c.take k_c = (c.nodes lid).log.take k_c := by
    by_cases heq : e_c.term = (c.nodes lid).term
    · exact cs.hleadPref L_c k_c e_c lid hblC hlc_kc hlid heq.symm
    · have hlt : e_c.term < (c.nodes lid).term := by
        have h1 := UInt32.le_iff_toNat_le.mp hec_le_lid
        have h2 : e_c.term.toNat ≠ (c.nodes lid).term.toNat := fun h => heq (UInt32.toNat_inj.mp h)
        exact UInt32.lt_iff_toNat_lt.mpr (by omega)
      obtain ⟨L_init, _, hel_init, _, htake_init, _, _⟩ := cs.helec_lead lid hlid
      have hinit_kc := electedLog_preserves_quorum cs hquorum rfl (c.nodes lid).term L_init hlt hel_init
      have hkc_le_init : k_c ≤ L_init.length := (logEntryAt_some_le_length hinit_kc).2
      have hlid_kc : logEntryAt (c.nodes lid).log k_c = some e_c :=
        logEntryAt_eq_of_take_eq hkc_le_init (by rw [List.take_length]; exact htake_init.symm) hinit_kc
      exact ⟨(logEntryAt_some_le_length hlid_kc).2,
        cs.hmatch L_c (c.nodes lid).log hblC (cs.hnodes lid).1 k_c e_c e_c hlc_kc hlid_kc rfl⟩
  -- Now `(c.nodes i).log` and `(c.nodes lid).log` agree on `take k` (via `L_c.take commit`)!
  have htake_k_i : (c.nodes i).log.take k = L_c.take k := by
    have h1 := congrArg (fun l => l.take k) htake_i
    simpa [List.take_take, Nat.min_eq_left hcomm] using h1
  have htake_k_lid : L_c.take k = (c.nodes lid).log.take k := by
    have hkle : k ≤ k_c := Nat.le_trans hcomm hcomm_le_kc
    have h1 := congrArg (fun l => l.take k) hmatch_kc.2
    simpa [List.take_take, Nat.min_eq_left hkle] using h1
  have htake_eq : (c.nodes i).log.take k = (c.nodes lid).log.take k := htake_k_i.trans htake_k_lid
  exact logEntryAt_eq_of_take_eq (Nat.le_refl k) htake_eq hent

-- ============================================================================
-- Handler lemmas for election start, `matched`, and `commit`
-- ============================================================================

/-- If `handleOut` yields a `.candidate` state, then either:
    (a) it started a new election (`s.term < out.state.term`, `out.state.term = s.term + 1`,
        `out.state.log = s.log`, `out.state.votes = setBit8 0 cfg.id`),
    (b) it accepted a granted `VoteReply` from `fromNode` (`inp = .msg fromNode (.voteReply s.term true)`,
        `s.role = .candidate`, `out.state.term = s.term`, `out.state.log = s.log`,
        `out.state.votes = setBit8 s.votes fromNode`), or
    (c) `s` was already a `.candidate` with the same `term`, `log`, and `votes`. -/
private theorem handleOut_candidate_full (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hcand : (handleOut cfg s now rand inp).state.role = .candidate) :
    let out := handleOut cfg s now rand inp
    (s.term < out.state.term ∧ out.state.log = s.log ∧ out.state.votes = setBit8 0 cfg.id)
      ∨ (∃ fromNode, inp = .msg fromNode (.voteReply s.term true)
          ∧ s.role = .candidate ∧ out.state.term = s.term ∧ out.state.log = s.log
          ∧ out.state.votes = setBit8 s.votes fromNode)
      ∨ (s.role = .candidate ∧ out.state.term = s.term ∧ out.state.log = s.log
          ∧ out.state.votes = s.votes) := by
  unfold handleOut at hcand ⊢
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only at hcand ⊢
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte] at hcand ⊢
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte] at hcand ⊢
          exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
          have hltMax : s.term.toNat < 0xFFFFFFFF := by
            have hne : s.term ≠ 0xFFFFFFFF := fun heq => by simp [heq] at hskip
            have hlt : s.term.toNat < 2 ^ 32 := s.term.toFin.isLt
            have hneNat : s.term.toNat ≠ 0xFFFFFFFF := fun h => hne (UInt32.toNat_inj.mp h)
            omega
          have hlt : s.term < s.term + 1 := by
            rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
            have h1 : (1 : UInt32).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by show s.term.toNat + 1 < 2 ^ 32; omega)]
            omega
          exact Or.inl ⟨hlt, trivial, trivial⟩
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte] at hcand ⊢
          by_cases hnl : (s.role != .leader) = true
          · simp only [hnl, ↓reduceIte] at hcand ⊢; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
          · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hcand ⊢; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
          exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
  | request _ _ =>
      dsimp only at hcand ⊢
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte] at hcand ⊢
        exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hcand
        have hrole : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        split at hcand
        · split at hcand <;> simp [hrole] at hcand
        · split at hcand <;> simp [hrole] at hcand
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only at hcand ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hcand ⊢ <;>
          · split at hcand
            · rename_i hw; simp only [hw, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
            · rename_i hnw; simp only [hnw, Bool.false_eq_true, ↓reduceIte]
              split at hcand
              · rename_i hlt; simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
              · rename_i hnlt; simp only [hnlt, ↓reduceIte]
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand
                  split at hcand <;> cases hcand
                · simp only [hgt, ↓reduceIte] at hcand ⊢
                  split at hcand
                  · rename_i hcv; simp only [hcv, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
                  · rename_i hncv; simp only [hncv, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
      | voteReply term granted =>
          dsimp only at hcand ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand; cases hcand
          · simp only [hgt, ↓reduceIte] at hcand ⊢
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte] at hcand ⊢
              exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcand ⊢
              have hcandS : s.role = .candidate := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign; exact hign.1.1
              have htermS : term = s.term := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign; exact hign.1.2
              have hgrS : granted = true := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign
                cases granted; exact absurd rfl hign.2; rfl
              by_cases hmaj : popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes
              · simp only [hmaj, ↓reduceIte] at hcand; cases hcand
              · simp only [hmaj, ↓reduceIte] at hcand ⊢
                exact Or.inr (Or.inl ⟨fromNode, by rw [htermS, hgrS], hcandS, trivial, trivial, rfl⟩)
      | appendEntries term _ _ _ _ _ =>
          dsimp only at hcand ⊢
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte] at hcand ⊢
            exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
          · simp only [hlt, ↓reduceIte] at hcand
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand
              split at hcand
              · cases hcand
              · rw [applyCommitted_role] at hcand; cases hcand
            · simp only [hgt, ↓reduceIte] at hcand
              split at hcand
              · cases hcand
              · rw [applyCommitted_role] at hcand; cases hcand
      | appendReply term _ _ _ =>
          dsimp only at hcand ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcand; cases hcand
          · simp only [hgt, ↓reduceIte] at hcand ⊢
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte] at hcand ⊢
              exact Or.inr (Or.inr ⟨hcand, trivial, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcand
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign
                exact hign.1
              split at hcand
              · rw [applyCommitted_role] at hcand; simp [hle] at hcand
              · simp [hle] at hcand

/-- Characterization of `out.state.matched` whenever `out.state.role = .leader`. -/
private theorem handleOut_matched_effect (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs)
    (hlead : (handleOut cfg s now rand inp).state.role = .leader) :
    let out := handleOut cfg s now rand inp
    (s.role = .candidate ∧ out.state.matched = Array.replicate 8 0)
      ∨ (s.role = .leader ∧ out.state.term = s.term ∧ out.state.matched = s.matched)
      ∨ (∃ fromNode matchIdx sa,
          inp = .msg fromNode (.appendReply s.term true matchIdx sa)
          ∧ s.role = .leader ∧ out.state.term = s.term ∧ out.state.log = s.log
          ∧ out.state.matched = s.matched.set! fromNode.toNat (max (s.matched[fromNode.toNat]!) matchIdx)) := by
  unfold handleOut at hlead ⊢
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only at hlead ⊢
      split at hlead
      · rename_i hte; simp only [hte, ↓reduceIte] at hlead ⊢
        split at hlead
        · rename_i hsk; simp only [hsk, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
        · cases hlead
      · rename_i hnte; simp only [hnte, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
        split at hlead
        · rename_i hhb; simp only [hhb, ↓reduceIte] at hlead ⊢
          split at hlead
          · rename_i hnl; simp only [hnl, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
          · rename_i hle; simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
        · rename_i hnhb; simp only [hnhb, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
  | request _ _ =>
      dsimp only at hlead ⊢
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte] at hlead ⊢; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
        have hle : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        split
        · split <;> exact Or.inr (Or.inl ⟨hle, rfl, rfl⟩)
        · split <;> exact Or.inr (Or.inl ⟨hle, rfl, rfl⟩)
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only at hlead ⊢
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hlead ⊢ <;>
          · split at hlead
            · rename_i hw; simp only [hw, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
            · rename_i hnw; simp only [hnw, Bool.false_eq_true, ↓reduceIte]
              split at hlead
              · rename_i hlt; simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
              · rename_i hnlt; simp only [hnlt, ↓reduceIte]
                by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead
                  split at hlead <;> cases hlead
                · simp only [hgt, ↓reduceIte] at hlead ⊢
                  split at hlead
                  · rename_i hcv; simp only [hcv, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
                  · rename_i hncv; simp only [hncv, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
      | voteReply term granted =>
          dsimp only at hlead ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead; cases hlead
          · simp only [hgt, ↓reduceIte] at hlead ⊢
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte] at hlead ⊢
              exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
              have hcandS : s.role = .candidate := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
                  Decidable.not_not] at hign; exact hign.1.1
              by_cases hmaj : popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes
              · simp only [hmaj, ↓reduceIte]; exact Or.inl ⟨hcandS, trivial⟩
              · simp only [hmaj, ↓reduceIte] at hlead; simp [hcandS] at hlead
      | appendEntries term _ _ _ _ _ =>
          dsimp only at hlead ⊢
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte] at hlead ⊢
            exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
          · simp only [hlt, ↓reduceIte] at hlead
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead
              split at hlead
              · cases hlead
              · rw [applyCommitted_role] at hlead; cases hlead
            · simp only [hgt, ↓reduceIte] at hlead
              split at hlead
              · cases hlead
              · rw [applyCommitted_role] at hlead; cases hlead
      | appendReply term ok matchIdx sa =>
          dsimp only at hlead ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlead; cases hlead
          · simp only [hgt, ↓reduceIte] at hlead ⊢
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte] at hlead ⊢
              exact Or.inr (Or.inl ⟨hlead, trivial, trivial⟩)
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hlead ⊢
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign; exact hign.1
              have hteq : term = s.term := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign; exact hign.2
              by_cases hok : ok = true
              · simp only [hok, ↓reduceIte]
                right; right
                refine ⟨fromNode, matchIdx, sa, by rw [hteq], hle, ?_, ?_, ?_⟩
                · exact applyCommitted_term _ true
                · exact applyCommitted_log _ true
                · exact applyCommitted_matched _ true
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                exact Or.inr (Or.inl ⟨hle, trivial, trivial⟩)

/-- Characterization of `out.state.commit` for any non-boot input. -/
private theorem handleOut_commit_effect (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs) :
    let out := handleOut cfg s now rand inp
    out.state.commit = s.commit
      ∨ (∃ fromNode t prevIdx prevTerm lc sa entries,
          inp = .msg fromNode (.appendEntries t prevIdx prevTerm lc sa entries)
          ∧ s.term ≤ t
          ∧ (prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm)
          ∧ out.state.term = t
          ∧ out.state.log = (mergeEntries s.log prevIdx entries).1
          ∧ lc > s.commit
          ∧ out.state.commit = max s.commit (min lc (prevIdx + entries.length.toUInt64)))
      ∨ (∃ fromNode matchIdx sa,
          inp = .msg fromNode (.appendReply s.term true matchIdx sa)
          ∧ s.role = .leader ∧ out.state.role = .leader
          ∧ out.state.term = s.term ∧ out.state.log = s.log
          ∧ out.state.matched = s.matched.set! fromNode.toNat (max (s.matched[fromNode.toNat]!) matchIdx)
          ∧ (out.state.commit = s.commit
              ∨ (s.commit < out.state.commit
                  ∧ out.state.commit ≤ lastLogIndex s.log
                  ∧ termAt s.log out.state.commit = s.term
                  ∧ ((List.range cfg.nodes.toNat).filter (fun p =>
                      decide ((if p.toUInt8 == cfg.id then lastLogIndex s.log
                        else out.state.matched[p]!) ≥ out.state.commit))).length ≥ majority cfg.nodes))) := by
  unfold handleOut
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only
      split
      · split <;> exact Or.inl rfl
      · split
        · split <;> exact Or.inl rfl
        · exact Or.inl rfl
  | request _ _ =>
      dsimp only
      split
      · exact Or.inl rfl
      · split
        · split <;> exact Or.inl rfl
        · split <;> exact Or.inl rfl
  | msg fromNode m =>
      cases m with
      | requestVote term _ _ =>
          dsimp only
          cases s.lastLeaderContact <;> dsimp only <;>
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]; split <;> exact Or.inl rfl
                · simp only [hgt, ↓reduceIte]; split <;> exact Or.inl rfl
      | voteReply term _ =>
          dsimp only
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]; exact Or.inl trivial
          · simp only [hgt, ↓reduceIte]
            split
            · exact Or.inl rfl
            · split <;> exact Or.inl rfl
      | appendEntries term prevIdx prevTerm lc sa entries =>
          dsimp only
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte]; exact Or.inl trivial
          · simp only [hlt, ↓reduceIte]
            have hge : s.term ≤ term := by
              have : ¬(term.toNat < s.term.toNat) := fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
              exact UInt32.le_iff_toNat_le.mpr (by omega)
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
              split
              · exact Or.inl rfl
              · rename_i hpok
                have hprev : prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm := by
                  have h1 : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm) = true := by
                    cases h : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm)
                    · simp [h] at hpok
                    · rfl
                  simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact h1
                by_cases hlc : lc > s.commit
                · right; left
                  refine ⟨fromNode, term, prevIdx, prevTerm, lc, sa, entries, rfl, hge, hprev,
                    by rw [applyCommitted_term], by rw [applyCommitted_log], hlc, ?_⟩
                  rw [applyCommitted_commit]; simp [hlc]
                · left; rw [applyCommitted_commit]; simp [hlc]
            · simp only [hgt, ↓reduceIte]
              have hteq : term = s.term := by
                have h1 : ¬(term.toNat < s.term.toNat) := fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
                have h2 : ¬(s.term.toNat < term.toNat) := fun h => hgt (UInt32.lt_iff_toNat_lt.mpr h)
                exact UInt32.toNat_inj.mp (by omega)
              split
              · exact Or.inl rfl
              · rename_i hpok
                have hprev : prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm := by
                  have h1 : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm) = true := by
                    cases h : (prevIdx == 0 || Option.map (fun x => x.term) (logAt s.log prevIdx) == some prevTerm)
                    · simp [h] at hpok
                    · rfl
                  simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact h1
                by_cases hlc : lc > s.commit
                · right; left
                  refine ⟨fromNode, term, prevIdx, prevTerm, lc, sa, entries, rfl, hge, hprev,
                    by rw [applyCommitted_term, hteq], by rw [applyCommitted_log], hlc, ?_⟩
                  rw [applyCommitted_commit]; simp [hlc]
                · left; rw [applyCommitted_commit]; simp [hlc]
      | appendReply term ok matchIdx sa =>
          dsimp only
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]; exact Or.inl trivial
          · simp only [hgt, ↓reduceIte]
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte]; exact Or.inl trivial
            · simp only [hign, Bool.false_eq_true, ↓reduceIte]
              have hle : s.role = .leader := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign; exact hign.1
              have hteq : term = s.term := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign; exact hign.2
              by_cases hok : ok = true
              · simp only [hok, ↓reduceIte]
                right; right
                refine ⟨fromNode, matchIdx, sa, by rw [hteq], hle,
                  by rw [applyCommitted_role]; exact hle,
                  applyCommitted_term _ true,
                  applyCommitted_log _ true,
                  applyCommitted_matched _ true, ?_⟩
                rw [applyCommitted_commit, applyCommitted_matched]
                exact computeNewCommit_spec cfg _
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial

-- ============================================================================
-- Base case, `partialStep` reduction, and `crash` step
-- ============================================================================

private theorem completeInv_initial {n : UInt8} {c : Cluster} (h : Initial c) : CompleteInv n c := by
  refine ⟨fun L => L = [], fun _ _ _ => False, fun _ _ => False, fun _ _ _ _ => False, ?_⟩
  refine {
    hmatch := fun _ _ h1 _ k _ _ he1 => by subst h1; cases k <;> simp [logEntryAt] at he1
    hpref := fun _ _ h1 => by subst h1; simp
    hmono := fun _ h1 => by subst h1; exact logTermsMono_nil
    hposTerm := fun _ _ h1 he => by subst h1; cases he
    hsameTerm := fun _ _ h1 _ k₁ _ _ _ he1 => by subst h1; cases k₁ <;> simp [logEntryAt] at he1
    hleadPref := fun _ k _ _ h1 he => by subst h1; cases k <;> simp [logEntryAt] at he
    hnodes := fun i => by rw [h.1 i, h.2.1 i]; exact ⟨rfl, rfl, fun _ he => by cases he⟩
    hnoReCand := fun t i he => False.elim (h.2.2.2 t i he)
    htermOrig := fun _ k _ h1 he => by subst h1; cases k <;> simp [logEntryAt] at he
    hlenBd := fun _ _ _ h1 he => by subst h1; simp at he
    helec_bl := fun _ _ hf => False.elim hf
    helec_lt := fun _ _ hf => False.elim hf
    helec_ex := fun _ _ hf => False.elim hf
    helec_lead := fun lid hlr => by rw [h.1 lid] at hlr; cases hlr
    hbl_elected := fun _ m _ h1 he => by subst h1; cases m <;> simp [logEntryAt] at he
    hcandLog_bl := fun _ _ _ hf => False.elim hf
    hcandLog_pos := fun _ _ _ hf => False.elim hf
    hcandLog_func := fun _ _ _ _ hf => False.elim hf
    hcandLog_term := fun _ _ _ hf => False.elim hf
    hcandLog_cur := fun cand hc => by rw [h.1 cand] at hc; cases hc
    hsentRV := fun _ _ _ _ _ hs => False.elim (h.2.2.1 _ hs)
    hsentVR := fun _ _ _ hs => False.elim (h.2.2.1 _ hs)
    hcandVotes := fun cand hc => by rw [h.1 cand] at hc; cases hc
    helec_quorum := fun _ _ hf => False.elim hf
    hrep_term := fun _ _ _ _ hf => False.elim hf
    hrep_persist := fun _ _ _ _ hf => False.elim hf
    hlead_rep := fun lid _ _ hlr => by rw [h.1 lid] at hlr; cases hlr
    hsentAE := fun _ _ _ _ _ _ _ _ hs => False.elim (h.2.2.1 _ hs)
    hsentAR := fun _ _ _ _ _ hs => False.elim (h.2.2.1 _ hs)
    hmatched := fun lid hlr => by rw [h.1 lid] at hlr; cases hlr
    hcommit := fun i hc => by rw [h.1 i] at hc; simp at hc
  }

/-- `stepPartialCluster` preserves `CompleteState` directly from `stepInputCluster`,
    because `stable` and `elected` are identical, `sent` is a subset, and `bootState`
    resets node `i` to `.follower` with `commit = 0` while preserving `log` and `term`. -/
private theorem completeState_of_partial {n : UInt8} {c : Cluster}
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input) (k : Nat)
    {blessed candLog electedLog rep}
    (cs : CompleteState n (stepInputCluster n .none c i now rand inp) blessed candLog electedLog rep)
    (hsm : StateMatchesStable (stepInputCluster n .none c i now rand inp)) :
    CompleteState n (stepPartialCluster n .none c i now rand inp k) blessed candLog electedLog rep := by
  have hstab_eq : (stepPartialCluster n .none c i now rand inp k).stable =
      (stepInputCluster n .none c i now rand inp).stable := rfl
  have helec_eq : (stepPartialCluster n .none c i now rand inp k).elected =
      (stepInputCluster n .none c i now rand inp).elected := rfl
  have hsent_sub : ∀ e, (stepPartialCluster n .none c i now rand inp k).sent e →
      (stepInputCluster n .none c i now rand inp).sent e := by
    intro e he
    rcases he with hold | ⟨rfl, hmem⟩
    · exact Or.inl hold
    · exact Or.inr ⟨rfl, List.mem_of_mem_take hmem⟩
  have hlog_eq : ∀ j, ((stepPartialCluster n .none c i now rand inp k).nodes j).log =
      ((stepInputCluster n .none c i now rand inp).nodes j).log := by
    intro j
    by_cases hji : j = i
    · subst hji
      have h := (cs.hnodes j).2.1
      simpa [stepPartialCluster, stepInputCluster, updateFn_self, bootState] using h
    · simp [stepPartialCluster, stepInputCluster, updateFn_other _ _ hji]
  have hterm_eq : ∀ j, ((stepPartialCluster n .none c i now rand inp k).nodes j).term =
      ((stepInputCluster n .none c i now rand inp).nodes j).term := by
    intro j
    by_cases hji : j = i
    · subst hji
      have h := (hsm j).1
      simpa [stepPartialCluster, stepInputCluster, updateFn_self, bootState] using h
    · simp [stepPartialCluster, stepInputCluster, updateFn_other _ _ hji]
  refine {
    hmatch := cs.hmatch
    hpref := cs.hpref
    hmono := cs.hmono
    hposTerm := cs.hposTerm
    hsameTerm := cs.hsameTerm
    hleadPref := fun L m e lid hL he hlr hlt => by
      by_cases hli : lid = i
      · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
      · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr hlt ⊢
        have := cs.hleadPref L m e lid hL he
          (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlr)
          (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlt)
        simpa [stepInputCluster, updateFn_other _ _ hli] using this
    hnodes := fun j => by
      rw [hlog_eq j, hterm_eq j, hstab_eq]
      exact cs.hnodes j
    hnoReCand := fun t j he => by
      rw [helec_eq] at he
      obtain ⟨hle, hnc⟩ := cs.hnoReCand t j he
      refine ⟨hle, ?_⟩
      by_cases hji : j = i
      · subst hji; intro ⟨hc, _⟩; simp [stepPartialCluster, updateFn_self, bootState] at hc
      · simpa [stepPartialCluster, stepInputCluster, updateFn_other _ _ hji] using hnc
    htermOrig := cs.htermOrig
    hlenBd := cs.hlenBd
    helec_bl := cs.helec_bl
    helec_lt := cs.helec_lt
    helec_ex := cs.helec_ex
    helec_lead := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
      · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr ⊢
        have := cs.helec_lead lid (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlr)
        simpa [stepInputCluster, updateFn_other _ _ hli] using this
    hbl_elected := cs.hbl_elected
    hcandLog_bl := cs.hcandLog_bl
    hcandLog_pos := cs.hcandLog_pos
    hcandLog_func := cs.hcandLog_func
    hcandLog_term := cs.hcandLog_term
    hcandLog_cur := fun cand hc => by
      by_cases hci : cand = i
      · subst hci; simp [stepPartialCluster, updateFn_self, bootState] at hc
      · simp only [stepPartialCluster, updateFn_other _ _ hci] at hc ⊢
        have := cs.hcandLog_cur cand (by simp only [stepInputCluster, updateFn_other _ _ hci]; exact hc)
        simpa [stepInputCluster, updateFn_other _ _ hci] using this
    hsentRV := fun cand dst t ci ct hs => cs.hsentRV cand dst t ci ct (hsent_sub _ hs)
    hsentVR := fun v cand t hs => cs.hsentVR v cand t (hsent_sub _ hs)
    hcandVotes := fun cand hc => by
      by_cases hci : cand = i
      · subst hci; simp [stepPartialCluster, updateFn_self, bootState] at hc
      · simp only [stepPartialCluster, updateFn_other _ _ hci] at hc ⊢
        have := cs.hcandVotes cand (by simp only [stepInputCluster, updateFn_other _ _ hci]; exact hc)
        simpa [stepInputCluster, updateFn_other _ _ hci] using this
    helec_quorum := cs.helec_quorum
    hrep_term := cs.hrep_term
    hrep_persist := fun t_c v m e hr => by
      rw [hlog_eq v, hstab_eq]
      exact cs.hrep_persist t_c v m e hr
    hlead_rep := fun lid m e hlr he ht => by
      by_cases hli : lid = i
      · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
      · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr he ht ⊢
        have := cs.hlead_rep lid m e
          (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlr)
          (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact he)
          (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact ht)
        simpa [stepInputCluster, updateFn_other _ _ hli] using this
    hsentAE := fun src dst t pi pt lc sa entries hs => cs.hsentAE src dst t pi pt lc sa entries (hsent_sub _ hs)
    hsentAR := fun v lid t mi sa hs => cs.hsentAR v lid t mi sa (hsent_sub _ hs)
    hmatched := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
      · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr ⊢
        have := cs.hmatched lid (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlr)
        simpa [stepInputCluster, updateFn_other _ _ hli] using this
    hcommit := fun j hc => by
      by_cases hji : j = i
      · subst hji; simp [stepPartialCluster, updateFn_self, bootState] at hc
      · simp only [stepPartialCluster, updateFn_other _ _ hji] at hc ⊢
        have := cs.hcommit j (by simp only [stepInputCluster, updateFn_other _ _ hji]; exact hc)
        simpa [stepInputCluster, updateFn_other _ _ hji] using this
  }

/-- `Step.crash` preserves `CompleteState`. -/
private theorem completeState_crash {n : UInt8} {c : Cluster}
    (i : NodeId) (hsm : StateMatchesStable c)
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep) :
    CompleteState n { c with nodes := updateFn c.nodes i (bootState (c.stable i)) }
      blessed candLog electedLog rep := by
  have hlog_eq : ∀ j, (updateFn c.nodes i (bootState (c.stable i)) j).log = (c.nodes j).log := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [updateFn_self, bootState]; exact (cs.hnodes j).2.1
    · simp [updateFn_other _ _ hji]
  have hterm_eq : ∀ j, (updateFn c.nodes i (bootState (c.stable i)) j).term = (c.nodes j).term := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [updateFn_self, bootState]; exact (hsm j).1
    · simp [updateFn_other _ _ hji]
  refine {
    hmatch := cs.hmatch
    hpref := cs.hpref
    hmono := cs.hmono
    hposTerm := cs.hposTerm
    hsameTerm := cs.hsameTerm
    hleadPref := fun L m e lid hL he hlr hlt => by
      by_cases hli : lid = i
      · subst hli; simp [updateFn_self, bootState] at hlr
      · simp only [updateFn_other _ _ hli] at hlr hlt ⊢
        exact cs.hleadPref L m e lid hL he hlr hlt
    hnodes := fun j => by rw [hlog_eq j, hterm_eq j]; exact cs.hnodes j
    hnoReCand := fun t j he => by
      obtain ⟨hle, hnc⟩ := cs.hnoReCand t j he
      refine ⟨hle, ?_⟩
      by_cases hji : j = i
      · subst hji; intro ⟨hc, _⟩; simp [updateFn_self, bootState] at hc
      · simpa [updateFn_other _ _ hji] using hnc
    htermOrig := cs.htermOrig
    hlenBd := cs.hlenBd
    helec_bl := cs.helec_bl
    helec_lt := cs.helec_lt
    helec_ex := cs.helec_ex
    helec_lead := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [updateFn_self, bootState] at hlr
      · simp only [updateFn_other _ _ hli] at hlr ⊢
        exact cs.helec_lead lid hlr
    hbl_elected := cs.hbl_elected
    hcandLog_bl := cs.hcandLog_bl
    hcandLog_pos := cs.hcandLog_pos
    hcandLog_func := cs.hcandLog_func
    hcandLog_term := cs.hcandLog_term
    hcandLog_cur := fun cand hc => by
      by_cases hci : cand = i
      · subst hci; simp [updateFn_self, bootState] at hc
      · simp only [updateFn_other _ _ hci] at hc ⊢
        exact cs.hcandLog_cur cand hc
    hsentRV := cs.hsentRV
    hsentVR := cs.hsentVR
    hcandVotes := fun cand hc => by
      by_cases hci : cand = i
      · subst hci; simp [updateFn_self, bootState] at hc
      · simp only [updateFn_other _ _ hci] at hc ⊢
        exact cs.hcandVotes cand hc
    helec_quorum := cs.helec_quorum
    hrep_term := cs.hrep_term
    hrep_persist := fun t_c v m e hr => by rw [hlog_eq v]; exact cs.hrep_persist t_c v m e hr
    hlead_rep := fun lid m e hlr he ht => by
      by_cases hli : lid = i
      · subst hli; simp [updateFn_self, bootState] at hlr
      · simp only [updateFn_other _ _ hli] at hlr he ht ⊢
        exact cs.hlead_rep lid m e hlr he ht
    hsentAE := cs.hsentAE
    hsentAR := cs.hsentAR
    hmatched := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [updateFn_self, bootState] at hlr
      · simp only [updateFn_other _ _ hli] at hlr ⊢
        exact cs.hmatched lid hlr
    hcommit := fun j hc => by
      by_cases hji : j = i
      · subst hji; simp [updateFn_self, bootState] at hc
      · simp only [updateFn_other _ _ hji] at hc ⊢
        exact cs.hcommit j hc
  }

/-- Shared helper: given `CompleteState` and an accepted `AppendEntries` matching `prevIdx`/`prevTerm`,
    extract `L_src.length` bound, `prevIdx.toNat + entries.length + 1 < UInt64.size`,
    `prevIdx.toNat + entries.length ≤ L_src.length`, and `log.take prevIdx = L_src.take prevIdx`. -/
private theorem ae_match_helpers {n : UInt8} {c : Cluster}
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep)
    {log L_src : List LogEntry} (hblLog : blessed log) (hblSrc : blessed L_src)
    {prevIdx : UInt64} {prevTerm : UInt32} {entries : List LogEntry}
    (hprevLog : prevIdx = 0 ∨ (logAt log prevIdx).map (·.term) = some prevTerm)
    (hprevSrc : prevIdx = 0
      ∨ (prevIdx.toNat ≤ L_src.length ∧ (logAt L_src prevIdx).map (·.term) = some prevTerm)
      ∨ (prevIdx.toNat > L_src.length ∧ prevTerm = 0))
    (hinc : ∀ off e, entries[off]? = some e → L_src[prevIdx.toNat + off]? = some e) :
    (log.take prevIdx.toNat = L_src.take prevIdx.toNat ∧ prevIdx.toNat ≤ L_src.length)
      ∧ prevIdx.toNat + entries.length ≤ L_src.length
      ∧ prevIdx.toNat + entries.length + 1 < UInt64.size := by
  have hprevMatch : log.take prevIdx.toNat = L_src.take prevIdx.toNat ∧ prevIdx.toNat ≤ L_src.length := by
    rcases hprevLog with rfl | hpl
    · exact ⟨by simp, Nat.zero_le _⟩
    · rcases hprevSrc with h0 | ⟨hleSrc, hps⟩ | ⟨_, hpt0⟩
      · rw [h0] at hpl; simp [logAt] at hpl
      · rw [logAt_eq_logEntryAt] at hpl hps
        cases h1 : logEntryAt log prevIdx.toNat with
        | none => rw [h1] at hpl; cases hpl
        | some e1 =>
            cases h2 : logEntryAt L_src prevIdx.toNat with
            | none => rw [h2] at hps; cases hps
            | some e2 =>
                rw [h1] at hpl; rw [h2] at hps
                have hteq : e1.term = e2.term :=
                  (Option.some.inj hpl).trans (Option.some.inj hps).symm
                exact ⟨cs.hmatch _ _ hblLog hblSrc prevIdx.toNat e1 e2 h1 h2 hteq, hleSrc⟩
      · rw [logAt_eq_logEntryAt] at hpl
        cases h1 : logEntryAt log prevIdx.toNat with
        | none => rw [h1] at hpl; cases hpl
        | some e1 =>
            rw [h1] at hpl
            have ht0 : e1.term = 0 := (Option.some.inj hpl).trans hpt0
            have hmem : e1 ∈ log := by
              cases hix : prevIdx.toNat with
              | zero => rw [hix] at h1; simp [logEntryAt] at h1
              | succ j => rw [hix] at h1; exact List.mem_of_getElem? h1
            have hpos := cs.hposTerm log e1 hblLog hmem
            rw [ht0] at hpos; simp at hpos
  have hlenEnt : prevIdx.toNat + entries.length ≤ L_src.length := by
    cases hne : entries.length with
    | zero => simpa using hprevMatch.2
    | succ m =>
        have hltm : m < entries.length := by omega
        have hlast : entries[m]? = some (entries[m]'hltm) := List.getElem?_eq_getElem hltm
        have hsrcLast := hinc m (entries[m]'hltm) hlast
        have := getElem?_some_lt hsrcLast
        omega
  have hlenSrc : L_src.length ≤ maxLogEntries + 2 ^ 32 := blessed_length_lt cs.hlenBd hblSrc
  have hbd64 : prevIdx.toNat + entries.length + 1 < UInt64.size := by
    change prevIdx.toNat + entries.length + 1 < 2 ^ 64
    unfold maxLogEntries at hlenSrc
    omega
  exact ⟨hprevMatch, hlenEnt, hbd64⟩

/-- `Step.torn` preserves `CompleteState` (all 4 ghost predicates remain unchanged). -/
private theorem completeState_torn {n : UInt8} {c : Cluster}
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input) (k : Nat)
    (hvalid : validInput c i inp)
    (hk : k < (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).walOps.length)
    (hsm : StateMatchesStable c)
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep) :
    CompleteState n (stepTornCluster n .none c i now rand inp k) blessed candLog electedLog rep := by
  have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
  have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
    (c.nodes i) (c.stable i) now rand inp hnb (hsm i)
  have hterm_mono : ∀ j, (c.stable j).term ≤ ((stepTornCluster n .none c i now rand inp k).stable j).term := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [stepTornCluster, updateFn_self]; exact hcore.2.2.2 k
    · simp [stepTornCluster, updateFn_other _ _ hji]
  let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
  -- Prove the two node-`i` obligations: (a) `blessed` & entry terms ≤ stable term, (b) `hrep_persist` at `i`.
  have hnode_i :
      (blessed ((stepTornCluster n .none c i now rand inp k).stable i).log
        ∧ ∀ e ∈ ((stepTornCluster n .none c i now rand inp k).stable i).log,
            e.term ≤ ((stepTornCluster n .none c i now rand inp k).stable i).term)
      ∧ (∀ t_c m e, rep t_c i m e →
          logEntryAt ((stepTornCluster n .none c i now rand inp k).stable i).log m = some e
          ∨ ∃ t'' L'', t_c < t'' ∧ t'' ≤ ((stepTornCluster n .none c i now rand inp k).stable i).term
              ∧ electedLog t'' L'' ∧ logEntryAt L'' m ≠ some e) := by
    have heff := handleOut_log_effect { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb
    rcases heff with
      ⟨_, hnoLog⟩
      | ⟨eNew, _, _, _, _, hwalEq, _⟩
      | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, htermOut, hprev, _, hwalOr⟩
    · -- Case 1: no log change
      have hlogEq : ((stepTornCluster n .none c i now rand inp k).stable i).log = (c.nodes i).log := by
        simp only [stepTornCluster, updateFn_self]
        have h := applyWalRecords_hardState_only (c.stable i) (out.walOps.take k)
          (fun r hr => hnoLog r (List.mem_of_mem_take hr))
        rw [h, (cs.hnodes i).2.1]
      refine ⟨⟨by rw [hlogEq]; exact (cs.hnodes i).1, fun e he => by
          rw [hlogEq] at he
          exact UInt32.le_trans ((cs.hnodes i).2.2 e he)
            (by rw [← (hsm i).1]; exact hterm_mono i)⟩,
        fun t_c m e hr => by
          rcases cs.hrep_persist t_c i m e hr with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl (by rw [hlogEq]; exact h1)
          · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (hterm_mono i), h3, h4⟩⟩
    · -- Case 2: leader append (`walOps.length = 1`, so `k = 0`)
      have hk0 : k = 0 := by rw [hwalEq] at hk; simp at hk; omega
      have hstabEq : (stepTornCluster n .none c i now rand inp k).stable i = c.stable i := by
        simp [stepTornCluster, updateFn_self, hk0, applyWalRecords]
      refine ⟨⟨by rw [hstabEq, (cs.hnodes i).2.1]; exact (cs.hnodes i).1, fun e he => by
          rw [hstabEq, (cs.hnodes i).2.1] at he
          rw [hstabEq, (hsm i).1]; exact (cs.hnodes i).2.2 e he⟩,
        fun t_c m e hr => by
          rw [hstabEq, (cs.hnodes i).2.1]
          exact cs.hrep_persist t_c i m e hr⟩
    · -- Case 3: follower merges `AppendEntries`
      rw [hinp] at hvalid
      obtain ⟨L_src, L_init, e_last, hblSrc, helInit, _, htakeInit, hlastSrc, hlastTerm,
        htmSrc, hprevSrc, hincSrc, _⟩ := cs.hsentAE fromNode i t prevIdx prevTerm lc sa entries hvalid
      obtain ⟨hprevMatch, hlenEnt, hbd64⟩ := ae_match_helpers cs (cs.hnodes i).1 hblSrc hprev hprevSrc hincSrc
      have hms := mergeEntries_spec blessed cs.hmatch (c.nodes i).log L_src (cs.hnodes i).1 hblSrc
        prevIdx entries hbd64 hprevMatch hincSrc
      have hnohs := mergeEntries_no_hardState (c.nodes i).log prevIdx entries
      -- Helper for applying a prefix `take m` of `mergeWal` to any `p` with `p.log = (c.nodes i).log` and `p.term = t`
      have hmerge_pref : ∀ (p : Persistent) (m : Nat), p.log = (c.nodes i).log → p.term = t →
          let res := applyWalRecords p ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take m)
          res.term = t ∧ blessed res.log ∧ ∀ e ∈ res.log, e.term ≤ t := by
        intro p m hpl hpt
        have htrm : (applyWalRecords p ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take m)).term = t := by
          rw [(applyWalRecords_no_hardState p _ (fun r hr => hnohs r (List.mem_of_mem_take hr))).1, hpt]
        refine ⟨htrm, ?_, ?_⟩
        · rcases hms.2.2 p m hpl with ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq]; exact cs.hpref _ q (cs.hnodes i).1
          · rw [hq]
            rcases hms.1 with h1 | h2
            · rw [h1]; exact cs.hpref _ q (cs.hnodes i).1
            · rw [h2]; exact cs.hpref _ q (cs.hpref _ _ hblSrc)
        · intro e he
          rcases hms.2.2 p m hpl with ⟨q, hq⟩ | ⟨q, hq⟩
          · rw [hq] at he
            exact UInt32.le_trans ((cs.hnodes i).2.2 e (List.mem_of_mem_take he)) hge
          · rw [hq] at he
            rcases hms.1 with h1 | h2
            · rw [h1] at he
              exact UInt32.le_trans ((cs.hnodes i).2.2 e (List.mem_of_mem_take he)) hge
            · rw [h2] at he
              exact htmSrc e (List.mem_of_mem_take (List.mem_of_mem_take he))
      -- Helper for `hrep_persist` under `mergeWal.take m` on `p` with `p.log = (c.nodes i).log` and `p.term = t`
      have hmerge_rep : ∀ (p : Persistent) (m : Nat), p.log = (c.nodes i).log → p.term = t →
          ∀ t_c idx e, rep t_c i idx e →
            logEntryAt (applyWalRecords p ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take m)).log idx = some e
            ∨ ∃ t'' L'', t_c < t'' ∧ t'' ≤ t ∧ electedLog t'' L'' ∧ logEntryAt L'' idx ≠ some e := by
        intro p m hpl hpt t_c idx e hr
        rcases cs.hrep_persist t_c i idx e hr with hold | ⟨t'', L'', h1, h2, h3, h4⟩
        · have hidx_len : idx ≤ (c.nodes i).log.length := (logEntryAt_some_le_length hold).2
          have htc_le_t : t_c ≤ t := UInt32.le_trans (cs.hrep_term t_c i idx e hr).1 (by rw [(hsm i).1]; exact hge)
          have he_term : e.term = t_c := (cs.hrep_term t_c i idx e hr).2
          by_cases hteq : t_c = t
          · left
            have hsame := cs.hsameTerm (c.nodes i).log L_src (cs.hnodes i).1 hblSrc
              idx L_src.length e e_last hold hlastSrc (by rw [he_term, hteq, hlastTerm])
            have hpp := (mergeEntries_preserves_prefix (c.nodes i).log L_src prevIdx entries idx
              hbd64 hprevMatch.2 hincSrc hidx_len hsame).2 p m hpl
            exact logEntryAt_eq_of_take_eq (Nat.le_refl idx) hpp.symm hold
          · have htc_lt_t : t_c < t := by
              have h1 := UInt32.le_iff_toNat_le.mp htc_le_t
              have h2 : t_c.toNat ≠ t.toNat := fun h => hteq (UInt32.toNat_inj.mp h)
              exact UInt32.lt_iff_toNat_lt.mpr (by omega)
            by_cases hsrc_has : logEntryAt L_src idx = some e
            · left
              have hidx_le_src : idx ≤ L_src.length := (logEntryAt_some_le_length hsrc_has).2
              have hsame : (c.nodes i).log.take (min idx L_src.length) = L_src.take (min idx L_src.length) := by
                rw [Nat.min_eq_left hidx_le_src]
                exact cs.hmatch (c.nodes i).log L_src (cs.hnodes i).1 hblSrc idx e e hold hsrc_has rfl
              have hpp := (mergeEntries_preserves_prefix (c.nodes i).log L_src prevIdx entries idx
                hbd64 hprevMatch.2 hincSrc hidx_len hsame).2 p m hpl
              exact logEntryAt_eq_of_take_eq (Nat.le_refl idx) hpp.symm hold
            · right
              refine ⟨t, L_init, htc_lt_t, UInt32.le_refl t, helInit, ?_⟩
              intro hinit_has
              apply hsrc_has
              have hle_init : idx ≤ L_init.length := (logEntryAt_some_le_length hinit_has).2
              exact logEntryAt_eq_of_take_eq hle_init (by rw [List.take_length]; exact htakeInit.symm) hinit_has
        · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [(hsm i).1]; exact hge), h3, h4⟩
      -- Now dispatch the two `hwalOr` shapes
      rcases hwalOr with hwe | hwe
      · have hst_t : (c.stable i).term = t := by
          have h1 := hcore.2.1
          rw [hwe] at h1
          rw [(applyWalRecords_no_hardState (c.stable i) _ hnohs).1] at h1
          exact h1.trans htermOut
        have hmp := hmerge_pref (c.stable i) k (cs.hnodes i).2.1 hst_t
        have hmr := hmerge_rep (c.stable i) k (cs.hnodes i).2.1 hst_t
        simp only [stepTornCluster, updateFn_self, hwe]
        refine ⟨⟨hmp.2.1, fun e he => by rw [hmp.1]; exact hmp.2.2 e he⟩,
          fun t_c idx e hr => by
            rcases hmr t_c idx e hr with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
            · exact Or.inl h1
            · exact Or.inr ⟨t'', L'', h1, by rw [hmp.1]; exact h2, h3, h4⟩⟩
      · cases k with
        | zero =>
            simp only [stepTornCluster, updateFn_self, List.take_zero, applyWalRecords, List.foldl_nil]
            refine ⟨⟨by rw [(cs.hnodes i).2.1]; exact (cs.hnodes i).1, fun e he => by
                rw [(cs.hnodes i).2.1] at he
                rw [(hsm i).1]; exact (cs.hnodes i).2.2 e he⟩,
              fun t_c idx e hr => by
                rw [(cs.hnodes i).2.1]; exact cs.hrep_persist t_c i idx e hr⟩
        | succ k' =>
            simp only [stepTornCluster, updateFn_self, hwe, List.take_succ_cons,
              applyWalRecords, List.foldl_cons, applyWalRecord]
            have hmp := hmerge_pref { (c.stable i) with term := t, votedFor := none } k'
              (cs.hnodes i).2.1 rfl
            have hmr := hmerge_rep { (c.stable i) with term := t, votedFor := none } k'
              (cs.hnodes i).2.1 rfl
            unfold applyWalRecords at hmp hmr
            refine ⟨⟨hmp.2.1, fun e he => by rw [hmp.1]; exact hmp.2.2 e he⟩,
              fun t_c idx e hr => by
                rcases hmr t_c idx e hr with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
                · exact Or.inl h1
                · exact Or.inr ⟨t'', L'', h1, by rw [hmp.1]; exact h2, h3, h4⟩⟩
  refine {
    hmatch := cs.hmatch
    hpref := cs.hpref
    hmono := cs.hmono
    hposTerm := cs.hposTerm
    hsameTerm := cs.hsameTerm
    hleadPref := fun L m e lid hL he hlr hlt => by
      by_cases hli : lid = i
      · subst hli; simp [stepTornCluster, updateFn_self, bootState] at hlr
      · simp only [stepTornCluster, updateFn_other _ _ hli] at hlr hlt ⊢
        exact cs.hleadPref L m e lid hL he hlr hlt
    hnodes := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [stepTornCluster, updateFn_self, bootState]
        refine ⟨by simpa [stepTornCluster, updateFn_self] using hnode_i.1.1, trivial,
          by simpa [stepTornCluster, updateFn_self] using hnode_i.1.2⟩
      · simp only [stepTornCluster, updateFn_other _ _ hji]
        exact cs.hnodes j
    hnoReCand := fun t j he => by
      obtain ⟨hle, hnc⟩ := cs.hnoReCand t j he
      refine ⟨UInt32.le_trans hle (hterm_mono j), ?_⟩
      by_cases hji : j = i
      · subst hji; intro ⟨hc, _⟩; simp [stepTornCluster, updateFn_self, bootState] at hc
      · simpa [stepTornCluster, updateFn_other _ _ hji] using hnc
    htermOrig := cs.htermOrig
    hlenBd := cs.hlenBd
    helec_bl := cs.helec_bl
    helec_lt := cs.helec_lt
    helec_ex := cs.helec_ex
    helec_lead := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [stepTornCluster, updateFn_self, bootState] at hlr
      · simp only [stepTornCluster, updateFn_other _ _ hli] at hlr ⊢
        exact cs.helec_lead lid hlr
    hbl_elected := cs.hbl_elected
    hcandLog_bl := cs.hcandLog_bl
    hcandLog_pos := cs.hcandLog_pos
    hcandLog_func := cs.hcandLog_func
    hcandLog_term := fun t cand L hc => UInt32.le_trans (cs.hcandLog_term t cand L hc) (hterm_mono cand)
    hcandLog_cur := fun cand hc => by
      by_cases hci : cand = i
      · subst hci; simp [stepTornCluster, updateFn_self, bootState] at hc
      · simp only [stepTornCluster, updateFn_other _ _ hci] at hc ⊢
        exact cs.hcandLog_cur cand hc
    hsentRV := cs.hsentRV
    hsentVR := fun v cand t hs =>
      let ⟨h1, h2, h3, h4⟩ := cs.hsentVR v cand t hs
      ⟨h1, UInt32.le_trans h2 (hterm_mono v), UInt32.le_trans h3 (hterm_mono cand), h4⟩
    hcandVotes := fun cand hc b hb8 hbit => by
      by_cases hci : cand = i
      · subst hci; simp [stepTornCluster, updateFn_self, bootState] at hc
      · simp only [stepTornCluster, updateFn_other _ _ hci] at hc hbit ⊢
        have ⟨h1, h2, h3⟩ := cs.hcandVotes cand hc b hb8 hbit
        exact ⟨h1, UInt32.le_trans h2 (hterm_mono b.toUInt8), h3⟩
    helec_quorum := fun t L_cand hel => by
      obtain ⟨p, hpMaj, hpVote⟩ := cs.helec_quorum t L_cand hel
      exact ⟨p, hpMaj, fun x hx hpx =>
        let ⟨h1, h2⟩ := hpVote x hx hpx
        ⟨UInt32.le_trans h1 (hterm_mono x.toUInt8), h2⟩⟩
    hrep_term := fun t_c v m e hr =>
      let ⟨h1, h2⟩ := cs.hrep_term t_c v m e hr
      ⟨UInt32.le_trans h1 (hterm_mono v), h2⟩
    hrep_persist := fun t_c v m e hr => by
      by_cases hvi : v = i
      · subst hvi
        simp only [stepTornCluster, updateFn_self, bootState]
        simpa [stepTornCluster, updateFn_self] using hnode_i.2 t_c m e hr
      · simp only [stepTornCluster, updateFn_other _ _ hvi]
        exact cs.hrep_persist t_c v m e hr
    hlead_rep := fun lid m e hlr he ht => by
      by_cases hli : lid = i
      · subst hli; simp [stepTornCluster, updateFn_self, bootState] at hlr
      · simp only [stepTornCluster, updateFn_other _ _ hli] at hlr he ht ⊢
        exact cs.hlead_rep lid m e hlr he ht
    hsentAE := cs.hsentAE
    hsentAR := cs.hsentAR
    hmatched := fun lid hlr => by
      by_cases hli : lid = i
      · subst hli; simp [stepTornCluster, updateFn_self, bootState] at hlr
      · simp only [stepTornCluster, updateFn_other _ _ hli] at hlr ⊢
        exact cs.hmatched lid hlr
    hcommit := fun j hc => by
      by_cases hji : j = i
      · subst hji; simp [stepTornCluster, updateFn_self, bootState] at hc
      · simp only [stepTornCluster, updateFn_other _ _ hji] at hc ⊢
        exact cs.hcommit j hc
  }

/-- Helper: if `L` is blessed and `blessed' := fun L => blessed L ∨ L = L₀ ++ [eNew]` where `L₀` is
    a blessed log with `eNew.term = t`, `∀ x ∈ L₀, x.term ≤ t`, and every blessed entry of term `t`
    is a prefix of `L₀`, then `hsameTerm` is preserved. -/
private theorem extend_blessed_sameTerm
    {blessed : List LogEntry → Prop}
    (hsame : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
      ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
        e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂))
    {L₀ : List LogEntry} {eNew : LogEntry}
    (hL₀ : blessed L₀)
    (hprefT : ∀ L k e, blessed L → logEntryAt L k = some e → e.term = eNew.term →
      k ≤ L₀.length ∧ L.take k = L₀.take k) :
    ∀ L₁ L₂, (blessed L₁ ∨ L₁ = L₀ ++ [eNew]) → (blessed L₂ ∨ L₂ = L₀ ++ [eNew]) →
      ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
        e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂) := by
  intro L₁ L₂ h1 h2 k₁ k₂ e₁ e₂ he₁ he₂ hteq
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · exact hsame L₁ L₂ h1 h2 k₁ k₂ e₁ e₂ he₁ he₂ hteq
  · have hk2 := (logEntryAt_some_le_length he₂).2
    simp only [List.length_append, List.length_singleton] at hk2
    by_cases hle2 : k₂ ≤ L₀.length
    · rw [logEntryAt_append_singleton_lt hle2] at he₂
      rw [List.take_append_of_le_length (Nat.le_trans (Nat.min_le_right k₁ k₂) hle2)]
      exact hsame L₁ L₀ h1 hL₀ k₁ k₂ e₁ e₂ he₁ he₂ hteq
    · have hk2eq : k₂ = L₀.length + 1 := by omega
      subst hk2eq
      rw [logEntryAt_append_singleton_eq] at he₂
      have heq2 : e₂ = eNew := Option.some.inj he₂.symm
      subst heq2
      obtain ⟨hk1le, htk1⟩ := hprefT L₁ k₁ e₁ h1 he₁ hteq
      rw [Nat.min_eq_left (by omega : k₁ ≤ L₀.length + 1),
        List.take_append_of_le_length hk1le, htk1]
  · have hk1 := (logEntryAt_some_le_length he₁).2
    simp only [List.length_append, List.length_singleton] at hk1
    by_cases hle1 : k₁ ≤ L₀.length
    · rw [logEntryAt_append_singleton_lt hle1] at he₁
      rw [List.take_append_of_le_length (Nat.le_trans (Nat.min_le_left k₁ k₂) hle1)]
      exact hsame L₀ L₂ hL₀ h2 k₁ k₂ e₁ e₂ he₁ he₂ hteq
    · have hk1eq : k₁ = L₀.length + 1 := by omega
      subst hk1eq
      rw [logEntryAt_append_singleton_eq] at he₁
      have heq1 : e₁ = eNew := Option.some.inj he₁.symm
      subst heq1
      obtain ⟨hk2le, htk2⟩ := hprefT L₂ k₂ e₂ h2 he₂ hteq.symm
      rw [Nat.min_eq_right (by omega : k₂ ≤ L₀.length + 1),
        List.take_append_of_le_length hk2le, htk2]
  · rfl

/-- `Step.input` preserves `CompleteInv`. -/
private theorem completeState_input {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (hr : Reachable n .none c)
    (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input)
    (hi : i.toNat < n.toNat) (hvalid : validInput c i inp)
    {blessed candLog electedLog rep}
    (cs : CompleteState n c blessed candLog electedLog rep) :
    ∃ blessed' candLog' electedLog' rep',
      CompleteState n (stepInputCluster n .none c i now rand inp) blessed' candLog' electedLog' rep' := by
  have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
  have hsm : StateMatchesStable c := reachable_stateMatchesStable hr
  have hr' : Reachable n .none (stepInputCluster n .none c i now rand inp) := by
    obtain ⟨c₀, hinit, hsteps⟩ := hr
    exact ⟨c₀, hinit, ReflTransGen.tail hsteps (Step.input i now rand inp hi hvalid)⟩
  have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
  have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
    (c.nodes i) (c.stable i) now rand inp hnb (hsm i)
  let c' := stepInputCluster n .none c i now rand inp
  let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
  have hstab_i : c'.stable i = applyWalRecords (c.stable i) out.walOps := by
    simp [c', stepInputCluster, updateFn_self, hns, out]
  have hstab_i_term : (c'.stable i).term = out.state.term := by
    rw [hstab_i]; exact hcore.2.1
  have hterm_mono : ∀ j, (c.stable j).term ≤ (c'.stable j).term := by
    intro j
    by_cases hji : j = i
    · subst hji; rw [hstab_i_term, (hsm j).1]; exact hcore.1
    · simp [c', stepInputCluster, updateFn_other _ _ hji]
  have hterm_i_le : (c.nodes i).term ≤ out.state.term := hcore.1
  -- Uniform definitions of the 4 updated ghost predicates
  let blessed' : List LogEntry → Prop := fun L => blessed L ∨ L = out.state.log
  let candLog' : UInt32 → NodeId → List LogEntry → Prop :=
    fun t cand L => candLog t cand L
      ∨ (cand = i ∧ out.state.role = .candidate ∧ t = out.state.term ∧ L = out.state.log)
  let electedLog' : UInt32 → List LogEntry → Prop :=
    fun t L => electedLog t L
      ∨ (out.state.role = .leader ∧ (c.nodes i).role = .candidate ∧ t = out.state.term ∧ L = (c.nodes i).log)
  let rep' : UInt32 → NodeId → Nat → LogEntry → Prop :=
    fun t_c v k e => rep t_c v k e
      ∨ (v = i ∧ t_c = out.state.term ∧ logEntryAt out.state.log k = some e ∧ e.term = out.state.term)
  -- Helper: if `i` transitions from `.candidate` to `.leader`, no leader was previously elected in `out.state.term`.
  have hno_prev_elec : out.state.role = .leader → (c.nodes i).role = .candidate →
      ∀ lid, ¬ c.elected out.state.term lid := by
    intro hlr hcr lid hlid
    have htermEq : out.state.term = (c.nodes i).term := by
      rcases handleOut_leader_origin { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb hlr with
        ⟨hlS, _⟩ | ⟨_, _, _, htS, _⟩
      · rw [hcr] at hlS; cases hlS
      · exact htS
    have heqLid : lid = i :=
      election_safety_history hn hr' out.state.term lid i (Or.inl hlid)
        (Or.inr ⟨rfl, hlr, rfl⟩)
    subst heqLid
    exact (cs.hnoReCand out.state.term lid hlid).2 ⟨hcr, htermEq.symm⟩
  -- Helper: `hnoReCand'` holds for `c'`
  have hnoReCand' : ∀ t j, c'.elected t j →
      t ≤ (c'.stable j).term ∧ ¬((c'.nodes j).role = .candidate ∧ (c'.nodes j).term = t) := by
    intro t j hej
    simp only [c', stepInputCluster, addElected] at hej
    rcases hej with hold | ⟨rfl, hlr, htr⟩
    · obtain ⟨hle, hnc⟩ := cs.hnoReCand t j hold
      refine ⟨UInt32.le_trans hle (hterm_mono j), ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [c', stepInputCluster, updateFn_self]
        intro ⟨hcr, hct⟩
        rcases handleOut_candidate_full { id := j, nodes := n, bug := .none } (c.nodes j) now rand inp hnb hcr with
          ⟨hlt, _, _⟩ | ⟨_, _, hcS, htS, _, _⟩ | ⟨hcS, htS, _, _⟩
        · change (c.nodes j).term < out.state.term at hlt
          rw [hct, ← (hsm j).1] at hlt
          have hbad := UInt32.lt_of_le_of_lt hle hlt
          exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp hbad)
        · exact hnc ⟨hcS, htS.symm.trans hct⟩
        · exact hnc ⟨hcS, htS.symm.trans hct⟩
      · simp only [c', stepInputCluster, updateFn_other _ _ hji]; exact hnc
    · refine ⟨by rw [← htr]; simpa [c', stepInputCluster, updateFn_self] using (by rw [hstab_i_term]; exact UInt32.le_refl _ : out.state.term ≤ (c'.stable j).term), ?_⟩
      simp only [c', stepInputCluster, updateFn_self]
      intro ⟨hcr, _⟩; rw [hlr] at hcr; cases hcr
  -- Dispatch `handleOut_log_effect` to establish all log-algebra properties and `hrep_persist` at `i`.
  have hlog_pkg :
      (∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
        ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
          e₁.term = e₂.term → L₁.take k = L₂.take k)
      ∧ (∀ L m, blessed' L → blessed' (L.take m))
      ∧ (∀ L, blessed' L → logTermsMono L)
      ∧ (∀ L e, blessed' L → e ∈ L → 1 ≤ e.term.toNat)
      ∧ (∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
        ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
          e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂))
      ∧ (∀ L k e lid, blessed' L → logEntryAt L k = some e →
          (c'.nodes lid).role = .leader → (c'.nodes lid).term = e.term →
          k ≤ (c'.nodes lid).log.length ∧ L.take k = (c'.nodes lid).log.take k)
      ∧ ((c'.stable i).log = out.state.log ∧ ∀ e ∈ out.state.log, e.term ≤ out.state.term)
      ∧ (∀ L k e, blessed' L → logEntryAt L k = some e → ∃ lid, c'.elected e.term lid)
      ∧ (∀ L j e, blessed' L → L[j]? = some e → maxLogEntries ≤ j → j - maxLogEntries ≤ e.term.toNat)
      ∧ (∀ lid, (c'.nodes lid).role = .leader →
          ∃ L_init e_last,
            electedLog' (c'.nodes lid).term L_init
            ∧ L_init.length < (c'.nodes lid).log.length
            ∧ (c'.nodes lid).log.take L_init.length = L_init
            ∧ logEntryAt (c'.nodes lid).log (c'.nodes lid).log.length = some e_last
            ∧ e_last.term = (c'.nodes lid).term)
      ∧ (∀ L m e', blessed' L → logEntryAt L m = some e' →
          ∃ L_init, electedLog' e'.term L_init ∧ L_init.length < m ∧ L.take L_init.length = L_init)
      ∧ (∀ t_c m e, rep t_c i m e →
          logEntryAt out.state.log m = some e
          ∨ ∃ t'' L'', t_c < t'' ∧ t'' ≤ out.state.term ∧ electedLog' t'' L'' ∧ logEntryAt L'' m ≠ some e)
      ∧ (∀ v lid t matchIdx sa,
          c.sent { src := v, dst := lid, msg := .appendReply t true matchIdx sa } →
          ∀ L k e, blessed' L → 1 ≤ k → k ≤ matchIdx.toNat →
            logEntryAt L k = some e → e.term = t → rep' t v k e) := by
    -- Helper when `blessed out.state.log` already holds (Cases 1 and 3!)
    have hbl_same_helper :
        blessed out.state.log →
        (c'.stable i).log = out.state.log →
        (∀ e ∈ out.state.log, e.term ≤ out.state.term) →
        (out.state.role = .leader → (c.nodes i).role = .leader ∧ out.state.term = (c.nodes i).term ∧ out.state.log = (c.nodes i).log) →
        (∀ t_c m e, rep t_c i m e →
          logEntryAt out.state.log m = some e
          ∨ ∃ t'' L'', t_c < t'' ∧ t'' ≤ out.state.term ∧ electedLog' t'' L'' ∧ logEntryAt L'' m ≠ some e) →
        (∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
          ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
            e₁.term = e₂.term → L₁.take k = L₂.take k)
        ∧ (∀ L m, blessed' L → blessed' (L.take m))
        ∧ (∀ L, blessed' L → logTermsMono L)
        ∧ (∀ L e, blessed' L → e ∈ L → 1 ≤ e.term.toNat)
        ∧ (∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
          ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
            e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂))
        ∧ (∀ L k e lid, blessed' L → logEntryAt L k = some e →
            (c'.nodes lid).role = .leader → (c'.nodes lid).term = e.term →
            k ≤ (c'.nodes lid).log.length ∧ L.take k = (c'.nodes lid).log.take k)
        ∧ ((c'.stable i).log = out.state.log ∧ ∀ e ∈ out.state.log, e.term ≤ out.state.term)
        ∧ (∀ L k e, blessed' L → logEntryAt L k = some e → ∃ lid, c'.elected e.term lid)
        ∧ (∀ L j e, blessed' L → L[j]? = some e → maxLogEntries ≤ j → j - maxLogEntries ≤ e.term.toNat)
        ∧ (∀ lid, (c'.nodes lid).role = .leader →
            ∃ L_init e_last,
              electedLog' (c'.nodes lid).term L_init
              ∧ L_init.length < (c'.nodes lid).log.length
              ∧ (c'.nodes lid).log.take L_init.length = L_init
              ∧ logEntryAt (c'.nodes lid).log (c'.nodes lid).log.length = some e_last
              ∧ e_last.term = (c'.nodes lid).term)
        ∧ (∀ L m e', blessed' L → logEntryAt L m = some e' →
            ∃ L_init, electedLog' e'.term L_init ∧ L_init.length < m ∧ L.take L_init.length = L_init)
        ∧ (∀ t_c m e, rep t_c i m e →
            logEntryAt out.state.log m = some e
            ∨ ∃ t'' L'', t_c < t'' ∧ t'' ≤ out.state.term ∧ electedLog' t'' L'' ∧ logEntryAt L'' m ≠ some e)
        ∧ (∀ v lid t matchIdx sa,
            c.sent { src := v, dst := lid, msg := .appendReply t true matchIdx sa } →
            ∀ L k e, blessed' L → 1 ≤ k → k ≤ matchIdx.toNat →
              logEntryAt L k = some e → e.term = t → rep' t v k e) := by
      intro hblOut hstabL htmOut hleadStay hrepP
      have hbl_eq : ∀ L, blessed' L → blessed L := fun L hL => by
        rcases hL with h | rfl; exact h; exact hblOut
      refine ⟨
        fun L₁ L₂ h1 h2 => cs.hmatch L₁ L₂ (hbl_eq L₁ h1) (hbl_eq L₂ h2),
        fun L m hL => Or.inl (cs.hpref L m (hbl_eq L hL)),
        fun L hL => cs.hmono L (hbl_eq L hL),
        fun L e hL => cs.hposTerm L e (hbl_eq L hL),
        fun L₁ L₂ h1 h2 => cs.hsameTerm L₁ L₂ (hbl_eq L₁ h1) (hbl_eq L₂ h2),
        fun L k e lid hL he hlr hlt => by
          by_cases hli : lid = i
          · subst hli
            simp only [c', stepInputCluster, updateFn_self] at hlr hlt ⊢
            obtain ⟨hlS, htS, hlogS⟩ := hleadStay hlr
            rw [hlogS]
            exact cs.hleadPref L k e lid (hbl_eq L hL) he hlS (htS.symm.trans hlt)
          · simp only [c', stepInputCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            exact cs.hleadPref L k e lid (hbl_eq L hL) he hlr hlt,
        ⟨hstabL, htmOut⟩,
        fun L k e hL he =>
          let ⟨lid, hlid⟩ := cs.htermOrig L k e (hbl_eq L hL) he
          ⟨lid, Or.inl hlid⟩,
        fun L j e hL => cs.hlenBd L j e (hbl_eq L hL),
        fun lid hlr => by
          by_cases hli : lid = i
          · subst hli
            simp only [c', stepInputCluster, updateFn_self] at hlr ⊢
            obtain ⟨hlS, htS, hlogS⟩ := hleadStay hlr
            obtain ⟨L_init, e_last, h1, h2, h3, h4, h5⟩ := cs.helec_lead lid hlS
            exact ⟨L_init, e_last, Or.inl (by rw [htS]; exact h1), by rw [hlogS]; exact h2,
              by rw [hlogS]; exact h3, by rw [hlogS]; exact h4, by rw [htS]; exact h5⟩
          · simp only [c', stepInputCluster, updateFn_other _ _ hli] at hlr ⊢
            obtain ⟨L_init, e_last, h1, h2, h3, h4, h5⟩ := cs.helec_lead lid hlr
            exact ⟨L_init, e_last, Or.inl h1, h2, h3, h4, h5⟩,
        fun L m e' hL he' =>
          let ⟨L_init, h1, h2, h3⟩ := cs.hbl_elected L m e' (hbl_eq L hL) he'
          ⟨L_init, Or.inl h1, h2, h3⟩,
        hrepP,
        fun v lid t mi sa hs L k e hL hk hle he het =>
          Or.inl ((cs.hsentAR v lid t mi sa hs).2 L k e (hbl_eq L hL) hk hle he het)⟩
    have heff := handleOut_log_effect { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb
    rcases heff with
      ⟨hlogEq, hnoLog⟩
      | ⟨eNew, heTerm, hlogEq, hleadOut, htermOut, hwalEq, hcaseApp⟩
      | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, htermOut, hprev, hlogEq, hwalOr⟩
    · -- Case 1: no log change
      apply hbl_same_helper
      · rw [hlogEq]; exact (cs.hnodes i).1
      · rw [hstab_i, applyWalRecords_hardState_only (c.stable i) out.walOps hnoLog, (cs.hnodes i).2.1, hlogEq]
      · intro e he; rw [hlogEq] at he; exact UInt32.le_trans ((cs.hnodes i).2.2 e he) hterm_i_le
      · intro hlr
        rcases handleOut_leader_origin { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb hlr with
          ⟨hlS, htS⟩ | ⟨fromNode, hinp, hcandS, htS, hmaj⟩
        · exact ⟨hlS, htS, hlogEq⟩
        · -- Impossible: candidate winning election appends a no-op entry, changing `log`!
          change (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.log = (c.nodes i).log at hlogEq
          unfold handleOut at hlogEq
          rw [hinp] at hlogEq
          dsimp only at hlogEq
          have hngt : ¬((c.nodes i).term > (c.nodes i).term) := by
            intro h; exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp h)
          have hnign : (((c.nodes i).role != .candidate || (c.nodes i).term != (c.nodes i).term || !true) = false) := by
            simp [hcandS]
          simp only [hngt, ↓reduceIte, hnign, Bool.false_eq_true] at hlogEq
          split at hlogEq
          · have hlen' := congrArg List.length hlogEq; simp at hlen'
          · rename_i hnm; exact absurd hmaj hnm
      · intro t_c m e hr
        rw [hlogEq]
        rcases cs.hrep_persist t_c i m e hr with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [← hstab_i_term]; exact hterm_mono i), Or.inl h3, h4⟩
    · -- Case 2: leader appends single entry `eNew` with `eNew.term = (c.nodes i).term = out.state.term`
      have hbl_pref_t : ∀ L k e, blessed L → logEntryAt L k = some e → e.term = eNew.term →
          k ≤ (c.nodes i).log.length ∧ L.take k = (c.nodes i).log.take k := by
        intro L k e hL he het
        rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hlS, _⟩
        · obtain ⟨lid, hlid⟩ := cs.htermOrig L k e hL he
          rw [het, heTerm, ← htermOut] at hlid
          exact False.elim (hno_prev_elec hleadOut hcandS lid hlid)
        · exact cs.hleadPref L k e i hL he hlS (heTerm.symm.trans het.symm)
      have hfresh : ∀ L e₂, blessed L → logEntryAt L ((c.nodes i).log.length + 1) = some e₂ → e₂.term ≠ eNew.term := by
        intro L e₂ hL he₂ het
        have ⟨hle, _⟩ := hbl_pref_t L _ e₂ hL he₂ het
        omega
      have hbl'_eq : ∀ L, blessed' L ↔ blessed L ∨ L = (c.nodes i).log ++ [eNew] := fun L => by
        dsimp only [blessed']
        change blessed L ∨ L = (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.log ↔ _
        rw [hlogEq]
      have hmatch' : ∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
          ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
            e₁.term = e₂.term → L₁.take k = L₂.take k := by
        intro L₁ L₂ h1 h2 k e₁ e₂ he₁ he₂ hteq
        rw [hbl'_eq] at h1 h2
        rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
        · exact cs.hmatch L₁ L₂ h1 h2 k e₁ e₂ he₁ he₂ hteq
        · have hklen := (logEntryAt_some_le_length he₂).2
          simp only [List.length_append, List.length_singleton] at hklen
          by_cases hle : k ≤ (c.nodes i).log.length
          · rw [logEntryAt_append_singleton_lt hle] at he₂
            rw [List.take_append_of_le_length hle]
            exact cs.hmatch L₁ (c.nodes i).log h1 (cs.hnodes i).1 k e₁ e₂ he₁ he₂ hteq
          · have hkeq : k = (c.nodes i).log.length + 1 := by omega
            subst hkeq
            rw [logEntryAt_append_singleton_eq] at he₂
            have : e₂ = eNew := Option.some.inj he₂.symm
            subst this
            exact absurd hteq (hfresh L₁ e₁ h1 he₁)
        · have hklen := (logEntryAt_some_le_length he₁).2
          simp only [List.length_append, List.length_singleton] at hklen
          by_cases hle : k ≤ (c.nodes i).log.length
          · rw [logEntryAt_append_singleton_lt hle] at he₁
            rw [List.take_append_of_le_length hle]
            exact cs.hmatch (c.nodes i).log L₂ (cs.hnodes i).1 h2 k e₁ e₂ he₁ he₂ hteq
          · have hkeq : k = (c.nodes i).log.length + 1 := by omega
            subst hkeq
            rw [logEntryAt_append_singleton_eq] at he₁
            have : e₁ = eNew := Option.some.inj he₁.symm
            subst this
            exact absurd hteq.symm (hfresh L₂ e₂ h2 he₂)
        · rfl
      have hpref' : ∀ L m, blessed' L → blessed' (L.take m) := by
        intro L m hL
        rw [hbl'_eq] at hL ⊢
        rcases hL with hL | rfl
        · exact Or.inl (cs.hpref L m hL)
        · by_cases hm : m ≤ (c.nodes i).log.length
          · rw [List.take_append_of_le_length hm]; exact Or.inl (cs.hpref _ m (cs.hnodes i).1)
          · have hge : ((c.nodes i).log ++ [eNew]).length ≤ m := by simp; omega
            rw [List.take_of_length_le hge]; exact Or.inr rfl
      have hmono' : ∀ L, blessed' L → logTermsMono L := by
        intro L hL
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · exact cs.hmono L hL
        · exact logTermsMono_append_singleton (cs.hmono _ (cs.hnodes i).1)
            (fun e he => by rw [heTerm]; exact (cs.hnodes i).2.2 e he)
      have heNew_pos : 1 ≤ eNew.term.toNat := by
        rw [heTerm]
        rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hlS, _⟩
        · exact cs.hcandLog_pos _ i _ (cs.hcandLog_cur i hcandS)
        · obtain ⟨_, e_last, _, _, _, hlast, hlt⟩ := cs.helec_lead i hlS
          rw [← hlt]
          have hmem : e_last ∈ (c.nodes i).log := by
            cases hlen : (c.nodes i).log.length with
            | zero => rw [hlen] at hlast; simp [logEntryAt] at hlast
            | succ j => rw [hlen] at hlast; exact List.mem_of_getElem? hlast
          exact cs.hposTerm _ e_last (cs.hnodes i).1 hmem
      have hposTerm' : ∀ L e, blessed' L → e ∈ L → 1 ≤ e.term.toNat := by
        intro L e hL he
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · exact cs.hposTerm L e hL he
        · rw [List.mem_append, List.mem_singleton] at he
          rcases he with h1 | rfl
          · exact cs.hposTerm _ e (cs.hnodes i).1 h1
          · exact heNew_pos
      have hsameTerm' : ∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
          ∀ k₁ k₂ e₁ e₂, logEntryAt L₁ k₁ = some e₁ → logEntryAt L₂ k₂ = some e₂ →
            e₁.term = e₂.term → L₁.take (min k₁ k₂) = L₂.take (min k₁ k₂) := by
        intro L₁ L₂ h1 h2
        rw [hbl'_eq] at h1 h2
        exact extend_blessed_sameTerm cs.hsameTerm (cs.hnodes i).1 hbl_pref_t L₁ L₂ h1 h2
      have hleadPref' : ∀ L k e lid, blessed' L → logEntryAt L k = some e →
          (c'.nodes lid).role = .leader → (c'.nodes lid).term = e.term →
          k ≤ (c'.nodes lid).log.length ∧ L.take k = (c'.nodes lid).log.take k := by
        intro L k e lid hL he hlr hlt
        rw [hbl'_eq] at hL
        by_cases hli : lid = i
        · subst hli
          simp only [c', stepInputCluster, updateFn_self, hlogEq] at hlr hlt ⊢
          rcases hL with hL | rfl
          · have ⟨hle, htk⟩ := hbl_pref_t L k e hL he (hlt.symm.trans (htermOut.trans heTerm.symm))
            exact ⟨by simp; omega, by rw [List.take_append_of_le_length hle, htk]⟩
          · exact ⟨(logEntryAt_some_le_length he).2, rfl⟩
        · simp only [c', stepInputCluster, updateFn_other _ _ hli] at hlr hlt ⊢
          rcases hL with hL | rfl
          · exact cs.hleadPref L k e lid hL he hlr hlt
          · have hklen := (logEntryAt_some_le_length he).2
            simp only [List.length_append, List.length_singleton] at hklen
            by_cases hle : k ≤ (c.nodes i).log.length
            · rw [logEntryAt_append_singleton_lt hle] at he
              rw [List.take_append_of_le_length hle]
              exact cs.hleadPref _ k e lid (cs.hnodes i).1 he hlr hlt
            · have hkeq : k = (c.nodes i).log.length + 1 := by omega
              subst hkeq
              rw [logEntryAt_append_singleton_eq] at he
              have : e = eNew := Option.some.inj he.symm
              subst this
              -- Impossible: `lid ≠ i` cannot be leader in `eNew.term = out.state.term`!
              have := election_safety hn hr' lid i
                (by simp only [stepInputCluster, updateFn_other _ _ hli]; exact hlr)
                (by simp only [stepInputCluster, updateFn_self]; exact hleadOut)
                (by simp only [stepInputCluster, updateFn_other _ _ hli, updateFn_self]; rw [hlt, heTerm, ← htermOut])
              exact absurd this hli
      have hstabL : (c'.stable i).log = out.state.log := by
        rw [hstab_i, hwalEq, hlogEq]
        simp [applyWalRecords, applyWalRecord, (cs.hnodes i).2.1]
      have htmOut : ∀ e ∈ out.state.log, e.term ≤ out.state.term := by
        intro e he
        rw [hlogEq, List.mem_append, List.mem_singleton] at he
        rcases he with h1 | rfl
        · exact UInt32.le_trans ((cs.hnodes i).2.2 e h1) hterm_i_le
        · rw [heTerm, ← htermOut]; exact UInt32.le_refl _
      have helec_lead_i : ∃ L_init e_last,
          electedLog' out.state.term L_init
          ∧ L_init.length < out.state.log.length
          ∧ out.state.log.take L_init.length = L_init
          ∧ logEntryAt out.state.log out.state.log.length = some e_last
          ∧ e_last.term = out.state.term := by
        rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hlS, _⟩
        · refine ⟨(c.nodes i).log, eNew, Or.inr ⟨hleadOut, hcandS, rfl, rfl⟩,
            by rw [hlogEq]; simp,
            by rw [hlogEq, List.take_append_of_le_length (Nat.le_refl _), List.take_length],
            by rw [hlogEq, List.length_append, List.length_singleton]; exact logEntryAt_append_singleton_eq,
            heTerm.trans htermOut.symm⟩
        · obtain ⟨L_init, _, hel, hlen, htk, _, _⟩ := cs.helec_lead i hlS
          refine ⟨L_init, eNew, Or.inl (by rw [htermOut]; exact hel),
            by rw [hlogEq]; simp; omega,
            by rw [hlogEq, List.take_append_of_le_length (Nat.le_of_lt hlen), htk],
            by rw [hlogEq, List.length_append, List.length_singleton]; exact logEntryAt_append_singleton_eq,
            heTerm.trans htermOut.symm⟩
      refine ⟨hmatch', hpref', hmono', hposTerm', hsameTerm', hleadPref', ⟨hstabL, htmOut⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- htermOrig'
        intro L k e hL he
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · obtain ⟨lid, hlid⟩ := cs.htermOrig L k e hL he; exact ⟨lid, Or.inl hlid⟩
        · have hklen := (logEntryAt_some_le_length he).2
          simp only [List.length_append, List.length_singleton] at hklen
          by_cases hle : k ≤ (c.nodes i).log.length
          · rw [logEntryAt_append_singleton_lt hle] at he
            obtain ⟨lid, hlid⟩ := cs.htermOrig _ k e (cs.hnodes i).1 he; exact ⟨lid, Or.inl hlid⟩
          · have hkeq : k = (c.nodes i).log.length + 1 := by omega
            subst hkeq; rw [logEntryAt_append_singleton_eq] at he
            have : e = eNew := Option.some.inj he.symm; subst this
            exact ⟨i, Or.inr ⟨rfl, hleadOut, htermOut.trans heTerm.symm⟩⟩
      · -- hlenBd'
        intro L j e hL he hj
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · exact cs.hlenBd L j e hL he hj
        · by_cases hjlt : j < (c.nodes i).log.length
          · rw [List.getElem?_append_left hjlt] at he
            exact cs.hlenBd _ j e (cs.hnodes i).1 he hj
          · have hjeq : j = (c.nodes i).log.length := by
              have := getElem?_some_lt he; simp at this; omega
            subst hjeq
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            rcases hcaseApp with ⟨hcandS, _⟩ | ⟨_, hltCap⟩
            · by_cases hcapEq : (c.nodes i).log.length = maxLogEntries
              · rw [hcapEq, Nat.sub_self]; exact Nat.zero_le _
              · have hgtCap : maxLogEntries < (c.nodes i).log.length := Nat.lt_of_le_of_ne hj (Ne.symm hcapEq)
                have hprevIdx : maxLogEntries ≤ (c.nodes i).log.length - 1 := Nat.le_sub_one_of_lt hgtCap
                have hprevLt : (c.nodes i).log.length - 1 < (c.nodes i).log.length :=
                  Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap) Nat.zero_lt_one
                have hprevGet : (c.nodes i).log[(c.nodes i).log.length - 1]? =
                    some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) :=
                  List.getElem?_eq_getElem hprevLt
                have hprevBd := cs.hlenBd _ _ _ (cs.hnodes i).1 hprevGet hprevIdx
                have hprevLe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≤ (c.nodes i).term :=
                  (cs.hnodes i).2.2 _ (List.getElem_mem hprevLt)
                have hprevNe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≠ (c.nodes i).term := by
                  intro heqT
                  have hentry : logEntryAt (c.nodes i).log (c.nodes i).log.length =
                      some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) := by
                    have hpos : 0 < (c.nodes i).log.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap
                    have heq : (c.nodes i).log.length = ((c.nodes i).log.length - 1) + 1 :=
                      (Nat.sub_add_cancel hpos).symm
                    conv => lhs; rw [heq]
                    exact hprevGet
                  obtain ⟨lid', hlid'⟩ := cs.htermOrig _ _ _ (cs.hnodes i).1 hentry
                  rw [heqT, ← htermOut] at hlid'
                  exact hno_prev_elec hleadOut hcandS lid' hlid'
                have hltNat : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term.toNat < (c.nodes i).term.toNat := by
                  have h1 := UInt32.le_iff_toNat_le.mp hprevLe
                  have h2 : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term.toNat ≠ (c.nodes i).term.toNat :=
                    fun h => hprevNe (UInt32.toNat_inj.mp h)
                  omega
                rw [heTerm]
                have hsub1 : (c.nodes i).log.length - 1 + 1 = (c.nodes i).log.length :=
                  Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap)
                have hsubEq : (c.nodes i).log.length - maxLogEntries =
                    ((c.nodes i).log.length - 1 - maxLogEntries) + 1 := by
                  rw [← Nat.sub_add_comm hprevIdx, hsub1]
                rw [hsubEq]
                exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprevBd hltNat)
            · exact absurd hj (Nat.not_le_of_gt hltCap)
      · -- helec_lead'
        intro lid hlr
        by_cases hli : lid = i
        · subst hli
          simp only [c', stepInputCluster, updateFn_self] at hlr ⊢
          exact helec_lead_i
        · simp only [c', stepInputCluster, updateFn_other _ _ hli] at hlr ⊢
          obtain ⟨L_init, e_last, h1, h2, h3, h4, h5⟩ := cs.helec_lead lid hlr
          exact ⟨L_init, e_last, Or.inl h1, h2, h3, h4, h5⟩
      · -- hbl_elected'
        intro L m e' hL he'
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · obtain ⟨L_init, h1, h2, h3⟩ := cs.hbl_elected L m e' hL he'
          exact ⟨L_init, Or.inl h1, h2, h3⟩
        · have hklen := (logEntryAt_some_le_length he').2
          simp only [List.length_append, List.length_singleton] at hklen
          by_cases hle : m ≤ (c.nodes i).log.length
          · rw [logEntryAt_append_singleton_lt hle] at he'
            obtain ⟨L_init, h1, h2, h3⟩ := cs.hbl_elected _ m e' (cs.hnodes i).1 he'
            have hle_init : L_init.length ≤ (c.nodes i).log.length := by omega
            exact ⟨L_init, Or.inl h1, h2, by rw [List.take_append_of_le_length hle_init, h3]⟩
          · have hmeq : m = (c.nodes i).log.length + 1 := by omega
            subst hmeq; rw [logEntryAt_append_singleton_eq] at he'
            have : e' = eNew := Option.some.inj he'.symm; subst this
            obtain ⟨L_init, _, hel, hlen, htk, _, _⟩ := helec_lead_i
            rw [hlogEq] at hlen htk
            exact ⟨L_init, by rw [heTerm, ← htermOut]; exact hel, by simp at hlen ⊢; omega, htk⟩
      · -- hrep_persist at i
        intro t_c m e hr
        rcases cs.hrep_persist t_c i m e hr with hold | ⟨t'', L'', h1, h2, h3, h4⟩
        · left
          rw [hlogEq, logEntryAt_append_singleton_lt (logEntryAt_some_le_length hold).2]
          exact hold
        · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [← hstab_i_term]; exact hterm_mono i), Or.inl h3, h4⟩
      · -- old hsentAR for blessed'
        intro v lid t mi sa hs L k e hL hk hle he het
        rw [hbl'_eq] at hL
        rcases hL with hL | rfl
        · exact Or.inl ((cs.hsentAR v lid t mi sa hs).2 L k e hL hk hle he het)
        · have hklen := (logEntryAt_some_le_length he).2
          simp only [List.length_append, List.length_singleton] at hklen
          by_cases hk_le : k ≤ (c.nodes i).log.length
          · rw [logEntryAt_append_singleton_lt hk_le] at he
            exact Or.inl ((cs.hsentAR v lid t mi sa hs).2 _ k e (cs.hnodes i).1 hk hle he het)
          · have hkeq : k = (c.nodes i).log.length + 1 := by omega
            subst hkeq; rw [logEntryAt_append_singleton_eq] at he
            have : e = eNew := Option.some.inj he.symm; subst this
            obtain ⟨L_src, e_last, hblS, hlastS, hltS, hmiLe⟩ := (cs.hsentAR v lid t mi sa hs).1
            have ⟨hlenLe, _⟩ := hbl_pref_t L_src L_src.length e_last hblS hlastS (hltS.trans het.symm)
            omega
    · -- Case 3: follower merges `AppendEntries`
      rw [hinp] at hvalid
      obtain ⟨L_src, L_init, e_last, hblSrc, helInit, _, htakeInit, hlastSrc, hlastTerm,
        htmSrc, hprevSrc, hincSrc, _⟩ := cs.hsentAE fromNode i t prevIdx prevTerm lc sa entries hvalid
      obtain ⟨hprevMatch, hlenEnt, hbd64⟩ := ae_match_helpers cs (cs.hnodes i).1 hblSrc hprev hprevSrc hincSrc
      have hms := mergeEntries_spec blessed cs.hmatch (c.nodes i).log L_src (cs.hnodes i).1 hblSrc
        prevIdx entries hbd64 hprevMatch hincSrc
      apply hbl_same_helper
      · rw [hlogEq]
        rcases hms.1 with h1 | h2
        · rw [h1]; exact (cs.hnodes i).1
        · rw [h2]; exact cs.hpref L_src _ hblSrc
      · rw [hstab_i, hlogEq]
        rcases hwalOr with hwe | hwe
        · rw [hwe]; exact hms.2.1 (c.stable i) (cs.hnodes i).2.1
        · rw [hwe]
          simp only [applyWalRecords, List.foldl_cons, applyWalRecord]
          exact hms.2.1 { (c.stable i) with term := t, votedFor := none } (cs.hnodes i).2.1
      · intro e he
        rw [hlogEq] at he
        rw [htermOut]
        rcases hms.1 with h1 | h2
        · rw [h1] at he; exact UInt32.le_trans ((cs.hnodes i).2.2 e he) hge
        · rw [h2] at he; exact htmSrc e (List.mem_of_mem_take he)
      · intro hlr
        -- Impossible: `handleOut` on accepted `AppendEntries` sets `role := .follower`!
        change (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.role = .leader at hlr
        unfold handleOut at hlr
        rw [hinp] at hlr
        dsimp only at hlr
        have hnlt : ¬(t < (c.nodes i).term) := by
          intro h; exact Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp hge) (UInt32.lt_iff_toNat_lt.mp h)
        simp only [hnlt, ↓reduceIte] at hlr
        by_cases hgt : t > (c.nodes i).term
        · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlr
          split at hlr
          · cases hlr
          · rw [applyCommitted_role] at hlr; cases hlr
        · simp only [hgt, ↓reduceIte] at hlr
          split at hlr
          · cases hlr
          · rw [applyCommitted_role] at hlr; cases hlr
      · intro t_c m e hr
        rcases cs.hrep_persist t_c i m e hr with hold | ⟨t'', L'', h1, h2, h3, h4⟩
        · have hm_len : m ≤ (c.nodes i).log.length := (logEntryAt_some_le_length hold).2
          have htc_le_t : t_c ≤ t := UInt32.le_trans (cs.hrep_term t_c i m e hr).1 (by rw [(hsm i).1]; exact hge)
          have he_term : e.term = t_c := (cs.hrep_term t_c i m e hr).2
          by_cases hteq : t_c = t
          · left
            have hsame := cs.hsameTerm (c.nodes i).log L_src (cs.hnodes i).1 hblSrc
              m L_src.length e e_last hold hlastSrc (by rw [he_term, hteq, hlastTerm])
            have hpp := (mergeEntries_preserves_prefix (c.nodes i).log L_src prevIdx entries m
              hbd64 hprevMatch.2 hincSrc hm_len hsame).1
            rw [hlogEq]
            exact logEntryAt_eq_of_take_eq (Nat.le_refl m) hpp.symm hold
          · have htc_lt_t : t_c < t := by
              have h1 := UInt32.le_iff_toNat_le.mp htc_le_t
              have h2 : t_c.toNat ≠ t.toNat := fun h => hteq (UInt32.toNat_inj.mp h)
              exact UInt32.lt_iff_toNat_lt.mpr (by omega)
            by_cases hsrc_has : logEntryAt L_src m = some e
            · left
              have hm_le_src : m ≤ L_src.length := (logEntryAt_some_le_length hsrc_has).2
              have hsame : (c.nodes i).log.take (min m L_src.length) = L_src.take (min m L_src.length) := by
                rw [Nat.min_eq_left hm_le_src]
                exact cs.hmatch (c.nodes i).log L_src (cs.hnodes i).1 hblSrc m e e hold hsrc_has rfl
              have hpp := (mergeEntries_preserves_prefix (c.nodes i).log L_src prevIdx entries m
                hbd64 hprevMatch.2 hincSrc hm_len hsame).1
              rw [hlogEq]
              exact logEntryAt_eq_of_take_eq (Nat.le_refl m) hpp.symm hold
            · right
              refine ⟨t, L_init, htc_lt_t, by rw [htermOut]; exact UInt32.le_refl t, Or.inl helInit, ?_⟩
              intro hinit_has
              apply hsrc_has
              have hle_init : m ≤ L_init.length := (logEntryAt_some_le_length hinit_has).2
              exact logEntryAt_eq_of_take_eq hle_init (by rw [List.take_length]; exact htakeInit.symm) hinit_has
        · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [← hstab_i_term]; exact hterm_mono i), Or.inl h3, h4⟩
  obtain ⟨hmatch', hpref', hmono', hposTerm', hsameTerm', hleadPref', ⟨hstabL, htmOut⟩,
    htermOrig', hlenBd', helec_lead', hbl_elected', hrep_persist_i, hsentAR_old⟩ := hlog_pkg
  -- Prove `candLog'` properties
  have hcandLog_func' : ∀ t cand L₁ L₂, candLog' t cand L₁ → candLog' t cand L₂ → L₁ = L₂ := by
    intro t cand L₁ L₂ h1 h2
    have hnew_eq : ∀ L, candLog out.state.term i L → out.state.role = .candidate → L = out.state.log := by
      intro L hcL hcr
      rcases handleOut_candidate_full { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb hcr with
        ⟨hlt, _, _⟩ | ⟨_, _, hcS, htS, hlogS, _⟩ | ⟨hcS, htS, hlogS, _⟩
      · have hle := cs.hcandLog_term out.state.term i L hcL
        rw [(hsm i).1] at hle
        exact absurd (UInt32.lt_iff_toNat_lt.mp (UInt32.lt_of_le_of_lt hle hlt)) (Nat.lt_irrefl _)
      · rw [hlogS]; exact cs.hcandLog_func _ i L _ hcL (by rw [htS]; exact cs.hcandLog_cur i hcS)
      · rw [hlogS]; exact cs.hcandLog_func _ i L _ hcL (by rw [htS]; exact cs.hcandLog_cur i hcS)
    rcases h1 with h1 | ⟨rfl, hcr, rfl, rfl⟩ <;> rcases h2 with h2 | ⟨hce, hcr2, hte, hle⟩
    · exact cs.hcandLog_func t cand L₁ L₂ h1 h2
    · subst hce; subst hte; subst hle; exact hnew_eq L₁ h1 hcr2
    · exact (hnew_eq L₂ h2 hcr).symm
    · exact hle.symm
  have hcandLog_pos' : ∀ t cand L, candLog' t cand L → 1 ≤ t.toNat := by
    intro t cand L h
    rcases h with h | ⟨rfl, hcr, rfl, rfl⟩
    · exact cs.hcandLog_pos t cand L h
    · rcases handleOut_candidate_full { id := cand, nodes := n, bug := .none } (c.nodes cand) now rand inp hnb hcr with
        ⟨hlt, _, _⟩ | ⟨_, _, hcS, htS, _, _⟩ | ⟨hcS, htS, _, _⟩
      · have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
        change (c.nodes cand).term.toNat < out.state.term.toNat at hlt'
        omega
      · rw [htS]; exact cs.hcandLog_pos _ cand _ (cs.hcandLog_cur cand hcS)
      · rw [htS]; exact cs.hcandLog_pos _ cand _ (cs.hcandLog_cur cand hcS)
  -- Helper: any new `rep'` entry `(out.state.term, i, k, e)` has `t_c = out.state.term ≥ (c.stable i).term`,
  -- so it can NEVER satisfy `t_c < t` when `t ≤ (c.stable i).term`!
  have hrep_lift : ∀ v t, t ≤ (c.stable v).term →
      ∀ t_c k e, t_c < t → rep' t_c v k e → rep t_c v k e := by
    intro v t hle t_c k e hlt hr'
    rcases hr' with hold | ⟨rfl, rfl, _, _⟩
    · exact hold
    · have hbad : out.state.term < out.state.term :=
        UInt32.lt_of_lt_of_le hlt (UInt32.le_trans hle (by rw [(hsm v).1]; exact hterm_i_le))
      exact absurd (UInt32.lt_iff_toNat_lt.mp hbad) (Nat.lt_irrefl _)
  -- Prove `hsentVR'`
  have hsentVR' : ∀ v cand t, c'.sent { src := v, dst := cand, msg := .voteReply t true } →
      v.toNat < n.toNat ∧ t ≤ (c'.stable v).term ∧ t ≤ (c'.stable cand).term
      ∧ ∀ L_cand, candLog' t cand L_cand →
          ∀ t_c k e, t_c < t → rep' t_c v k e →
            (∃ L_v, blessed' L_v ∧ logEntryAt L_v k = some e ∧ logGE L_cand L_v)
            ∨ (∃ t'' L'', t_c < t'' ∧ t'' ≤ t ∧ electedLog' t'' L'' ∧ logEntryAt L'' k ≠ some e) := by
    intro v cand t hmem
    simp only [c', stepInputCluster, addSends] at hmem
    rcases hmem with hold | ⟨rfl, hnew⟩
    · obtain ⟨hvlt, hvterm, hcterm, hvv⟩ := cs.hsentVR v cand t hold
      refine ⟨hvlt, UInt32.le_trans hvterm (hterm_mono v), UInt32.le_trans hcterm (hterm_mono cand),
        fun L_cand hcl t_c k e hlt hr' => ?_⟩
      have hr := hrep_lift v t hvterm t_c k e hlt hr'
      have hcl_old : candLog t cand L_cand := by
        rcases hcl with h1 | ⟨rfl, hcr, rfl, rfl⟩
        · exact h1
        · rcases handleOut_candidate_full { id := cand, nodes := n, bug := .none } (c.nodes cand) now rand inp hnb hcr with
            ⟨hlt_c, _, _⟩ | ⟨_, _, hcS, htS, hlogS, _⟩ | ⟨hcS, htS, hlogS, _⟩
          · rw [(hsm cand).1] at hcterm
            exact absurd (UInt32.lt_iff_toNat_lt.mp (UInt32.lt_of_le_of_lt hcterm hlt_c)) (Nat.lt_irrefl _)
          · rw [htS, hlogS]; exact cs.hcandLog_cur cand hcS
          · rw [htS, hlogS]; exact cs.hcandLog_cur cand hcS
      rcases hvv L_cand hcl_old t_c k e hlt hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
      · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
      · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
    · obtain ⟨ci, ct, hinp, hup, _⟩ := handleOut_send_voteReply_true_uptodate
        { id := v, nodes := n, bug := .none } (c.nodes v) now rand inp cand t hnew
      have htOut : out.state.term = t :=
        (handleOut_send_voteReply_true { id := v, nodes := n, bug := .none } (c.nodes v) now rand inp cand t hnew).1
      rw [hinp] at hvalid
      obtain ⟨L_rv, hcl_rv, hci, hct⟩ := cs.hsentRV cand v t ci ct hvalid
      have hbl_rv : blessed L_rv := cs.hcandLog_bl t cand L_rv hcl_rv
      have hlen_rv : L_rv.length < UInt64.size := by
        have := blessed_length_lt cs.hlenBd hbl_rv; unfold maxLogEntries at this; change L_rv.length < 2 ^ 64; omega
      have hlen_v : (c.nodes v).log.length < UInt64.size := by
        have := blessed_length_lt cs.hlenBd (cs.hnodes v).1; unfold maxLogEntries at this; change _ < 2 ^ 64; omega
      have hge_rv : logGE L_rv (c.nodes v).log := by
        rw [← hci, ← hct] at hup
        exact isUpToDate_implies_logGE hlen_rv hlen_v hup
      refine ⟨hi, by rw [hstab_i_term, htOut]; exact UInt32.le_refl _,
        UInt32.le_trans (cs.hcandLog_term t cand L_rv hcl_rv) (hterm_mono cand),
        fun L_cand hcl t_c k e hlt hr' => ?_⟩
      have hL_eq : L_cand = L_rv := hcandLog_func' t cand L_cand L_rv hcl (Or.inl hcl_rv)
      subst hL_eq
      have hr : rep t_c v k e := by
        rcases hr' with hold | ⟨_, rfl, _, _⟩
        · exact hold
        · rw [htOut] at hlt; exact absurd (UInt32.lt_iff_toNat_lt.mp hlt) (Nat.lt_irrefl _)
      rcases cs.hrep_persist t_c v k e hr with hlog_v | ⟨t'', L'', h1, h2, h3, h4⟩
      · exact Or.inl ⟨(c.nodes v).log, Or.inl (cs.hnodes v).1, hlog_v, hge_rv⟩
      · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [(hsm v).1, ← htOut]; exact hterm_i_le), Or.inl h3, h4⟩
  -- Prove `hcandVotes'`
  have hcandVotes' : ∀ cand, (c'.nodes cand).role = .candidate →
      ∀ b, b < 8 → bitSet (c'.nodes cand).votes b.toUInt8 = true →
        b < n.toNat ∧ (c'.nodes cand).term ≤ (c'.stable b.toUInt8).term
        ∧ ∀ t_c k e, t_c < (c'.nodes cand).term → rep' t_c b.toUInt8 k e →
            (∃ L_v, blessed' L_v ∧ logEntryAt L_v k = some e ∧ logGE (c'.nodes cand).log L_v)
            ∨ (∃ t'' L'', t_c < t'' ∧ t'' ≤ (c'.nodes cand).term ∧ electedLog' t'' L'' ∧ logEntryAt L'' k ≠ some e) := by
    intro cand hcr b hb8 hbit
    by_cases hci : cand = i
    · subst hci
      simp only [c', stepInputCluster, updateFn_self] at hcr hbit ⊢
      rcases handleOut_candidate_full { id := cand, nodes := n, bug := .none } (c.nodes cand) now rand inp hnb hcr with
        ⟨hlt, hlogS, hvotes⟩ | ⟨fromNode, hinp, hcS, htS, hlogS, hvotes⟩ | ⟨hcS, htS, hlogS, hvotes⟩
      · -- Started new election! Only bit `cand` is set.
        rw [hvotes, bitSet_setBit8 0 cand (Nat.lt_of_lt_of_le hi hn) b hb8, bitSet_zero b hb8] at hbit
        rcases hbit with hf | rfl
        · cases hf
        · have hbEq : cand.toNat.toUInt8 = cand := UInt8.ofNat_toNat
          rw [hbEq, hlogS]
          refine ⟨hi, by simpa [c', stepInputCluster, updateFn_self] using (by rw [hstab_i_term]; exact UInt32.le_refl _ : out.state.term ≤ (c'.stable cand).term),
            fun t_c k e hlt_t hr' => ?_⟩
          have hr : rep t_c cand k e := by
            rcases hr' with hold | ⟨_, rfl, _, _⟩
            · exact hold
            · exact absurd (UInt32.lt_iff_toNat_lt.mp hlt_t) (Nat.lt_irrefl _)
          rcases cs.hrep_persist t_c cand k e hr with hlog_c | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl ⟨(c.nodes cand).log, Or.inl (cs.hnodes cand).1, hlog_c,
              Or.inr ⟨rfl, Nat.le_refl _⟩⟩
          · exact Or.inr ⟨t'', L'', h1, UInt32.le_trans h2 (by rw [(hsm cand).1]; exact UInt32.le_of_lt hlt),
              Or.inl h3, h4⟩
      · -- Accepted granted `VoteReply` from `fromNode`, stayed `.candidate`
        rw [hinp] at hvalid
        obtain ⟨hflt, hft, _, hfv⟩ := cs.hsentVR fromNode cand (c.nodes cand).term hvalid
        rw [hvotes, bitSet_setBit8 (c.nodes cand).votes fromNode (Nat.lt_of_lt_of_le hflt hn) b hb8] at hbit
        rw [htS, hlogS]
        rcases hbit with hold | rfl
        · obtain ⟨hblt, hbt, hbv⟩ := cs.hcandVotes cand hcS b hb8 hold
          refine ⟨hblt, UInt32.le_trans hbt (hterm_mono b.toUInt8), fun t_c k e hlt_t hr' => ?_⟩
          have hr := hrep_lift b.toUInt8 (c.nodes cand).term hbt t_c k e hlt_t hr'
          rcases hbv t_c k e hlt_t hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
          · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
        · have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
          rw [hfn]
          refine ⟨hflt, UInt32.le_trans hft (hterm_mono fromNode), fun t_c k e hlt_t hr' => ?_⟩
          have hr := hrep_lift fromNode (c.nodes cand).term hft t_c k e hlt_t hr'
          rcases hfv (c.nodes cand).log (cs.hcandLog_cur cand hcS) t_c k e hlt_t hr with
            ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
          · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
      · -- Unchanged candidate
        rw [hvotes] at hbit; rw [htS, hlogS]
        obtain ⟨hblt, hbt, hbv⟩ := cs.hcandVotes cand hcS b hb8 hbit
        refine ⟨hblt, UInt32.le_trans hbt (hterm_mono b.toUInt8), fun t_c k e hlt_t hr' => ?_⟩
        have hr := hrep_lift b.toUInt8 (c.nodes cand).term hbt t_c k e hlt_t hr'
        rcases hbv t_c k e hlt_t hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
        · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
        · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
    · simp only [c', stepInputCluster, updateFn_other _ _ hci] at hcr hbit ⊢
      obtain ⟨hblt, hbt, hbv⟩ := cs.hcandVotes cand hcr b hb8 hbit
      refine ⟨hblt, UInt32.le_trans hbt (hterm_mono b.toUInt8), fun t_c k e hlt_t hr' => ?_⟩
      have hr := hrep_lift b.toUInt8 (c.nodes cand).term hbt t_c k e hlt_t hr'
      rcases hbv t_c k e hlt_t hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
      · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
      · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
  -- Prove `helec_quorum'`
  have helec_quorum' : ∀ t L_cand, electedLog' t L_cand →
      ∃ p : Nat → Bool,
        ((List.range n.toNat).filter p).length * 2 > n.toNat
        ∧ ∀ x, x < n.toNat → p x = true →
            t ≤ (c'.stable x.toUInt8).term
            ∧ ∀ t_c k e, t_c < t → rep' t_c x.toUInt8 k e →
                (∃ L_v, blessed' L_v ∧ logEntryAt L_v k = some e ∧ logGE L_cand L_v)
                ∨ (∃ t'' L'', t_c < t'' ∧ t'' < t ∧ electedLog' t'' L'' ∧ logEntryAt L'' k ≠ some e) := by
    intro t L_cand hel
    rcases hel with hold | ⟨hlr, hcr, rfl, rfl⟩
    · obtain ⟨p, hpMaj, hpVote⟩ := cs.helec_quorum t L_cand hold
      refine ⟨p, hpMaj, fun x hx hpx => ?_⟩
      obtain ⟨htx, hvx⟩ := hpVote x hx hpx
      refine ⟨UInt32.le_trans htx (hterm_mono x.toUInt8), fun t_c k e hlt hr' => ?_⟩
      have hr := hrep_lift x.toUInt8 t htx t_c k e hlt hr'
      rcases hvx t_c k e hlt hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
      · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
      · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
    · rcases handleOut_leader_origin { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb hlr with
        ⟨hlS, _⟩ | ⟨fromNode, hinp, _, htS, hmaj⟩
      · rw [hcr] at hlS; cases hlS
      · rw [hinp] at hvalid
        obtain ⟨hflt, hft, _, hfv⟩ := cs.hsentVR fromNode i (c.nodes i).term hvalid
        let mask := setBit8 (c.nodes i).votes fromNode
        have hbound : ∀ b : Nat, b < 8 → bitSet mask b.toUInt8 = true → b < n.toNat := by
          intro b hb8 hbit
          dsimp only [mask] at hbit
          rw [bitSet_setBit8 (c.nodes i).votes fromNode (Nat.lt_of_lt_of_le hflt hn) b hb8] at hbit
          rcases hbit with hold | rfl
          · exact (cs.hcandVotes i hcr b hb8 hold).1
          · exact hflt
        have hlenMaj : ((List.range n.toNat).filter (fun b => bitSet mask b.toUInt8)).length * 2 > n.toNat := by
          rw [← popcount8_eq_range_n n hn mask hbound]
          change popcount8 mask ≥ majority n at hmaj
          unfold majority at hmaj; omega
        have hstrict : ∀ t'' L'', t'' ≤ out.state.term → electedLog t'' L'' → t'' < out.state.term := by
          intro t'' L'' hle hel''
          have hne : t'' ≠ out.state.term := by
            intro heq; subst heq
            obtain ⟨lid, hlid⟩ := cs.helec_ex _ L'' hel''
            exact hno_prev_elec hlr hcr lid hlid
          have h1 := UInt32.le_iff_toNat_le.mp hle
          have h2 : t''.toNat ≠ out.state.term.toNat := fun h => hne (UInt32.toNat_inj.mp h)
          exact UInt32.lt_iff_toNat_lt.mpr (by omega)
        refine ⟨fun b => bitSet mask b.toUInt8, hlenMaj, fun x hx hbit => ?_⟩
        have hx8 : x < 8 := Nat.lt_of_lt_of_le hx hn
        rw [bitSet_setBit8 (c.nodes i).votes fromNode (Nat.lt_of_lt_of_le hflt hn) x hx8] at hbit
        rcases hbit with hold | rfl
        · obtain ⟨_, hxt, hxv⟩ := cs.hcandVotes i hcr x hx8 hold
          refine ⟨by rw [htS]; exact UInt32.le_trans hxt (hterm_mono x.toUInt8), fun t_c k e hlt hr' => ?_⟩
          have hlt' : t_c < (c.nodes i).term := by rw [← htS]; exact hlt
          have hr := hrep_lift x.toUInt8 (c.nodes i).term hxt t_c k e hlt' hr'
          rcases hxv t_c k e hlt' hr with ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
          · exact Or.inr ⟨t'', L'', h1, hstrict t'' L'' (by rw [htS]; exact h2) h3, Or.inl h3, h4⟩
        · have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
          rw [hfn]
          refine ⟨by rw [htS]; exact UInt32.le_trans hft (hterm_mono fromNode), fun t_c k e hlt hr' => ?_⟩
          have hlt' : t_c < (c.nodes i).term := by rw [← htS]; exact hlt
          have hr := hrep_lift fromNode (c.nodes i).term hft t_c k e hlt' hr'
          rcases hfv (c.nodes i).log (cs.hcandLog_cur i hcr) t_c k e hlt' hr with
            ⟨L_v, h1, h2, h3⟩ | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl ⟨L_v, Or.inl h1, h2, h3⟩
          · exact Or.inr ⟨t'', L'', h1, hstrict t'' L'' (by rw [htS]; exact h2) h3, Or.inl h3, h4⟩
  -- Prove `hsentAR'`
  have hsentAR' : ∀ v lid t matchIdx sa,
      c'.sent { src := v, dst := lid, msg := .appendReply t true matchIdx sa } →
      (∃ L_src e_last, blessed' L_src ∧ logEntryAt L_src L_src.length = some e_last
        ∧ e_last.term = t ∧ matchIdx.toNat ≤ L_src.length)
      ∧ ∀ L k e, blessed' L → 1 ≤ k → k ≤ matchIdx.toNat →
          logEntryAt L k = some e → e.term = t → rep' t v k e := by
    intro v lid t matchIdx sa hmem
    simp only [c', stepInputCluster, addSends] at hmem
    rcases hmem with hold | ⟨rfl, hnew⟩
    · obtain ⟨L_src, e_last, h1, h2, h3, h4⟩ := (cs.hsentAR v lid t matchIdx sa hold).1
      exact ⟨⟨L_src, e_last, Or.inl h1, h2, h3, h4⟩, hsentAR_old v lid t matchIdx sa hold⟩
    · obtain ⟨prevIdx, prevTerm, lc, entries, hinp, hprev, hmi, hlogEq, htOut⟩ :=
        handleOut_send_appendReply_true { id := v, nodes := n, bug := .none } (c.nodes v) now rand inp lid t matchIdx sa hnew
      rw [hinp] at hvalid
      obtain ⟨L_src, _, e_last, hblSrc, _, _, _, hlastSrc, hlastTerm, _, hprevSrc, hincSrc, _⟩ :=
        cs.hsentAE lid v t prevIdx prevTerm lc sa entries hvalid
      obtain ⟨hprevMatch, hlenEnt, hbd64⟩ := ae_match_helpers cs (cs.hnodes v).1 hblSrc hprev hprevSrc hincSrc
      have hmi_nat : matchIdx.toNat = prevIdx.toNat + entries.length := by
        rw [hmi, UInt64.toNat_add]
        have hlen64 : entries.length.toUInt64.toNat = entries.length := by
          simp only [Nat.toUInt64, UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by change entries.length < UInt64.size; omega)
        rw [hlen64, Nat.mod_eq_of_lt (by change prevIdx.toNat + entries.length < UInt64.size; omega)]
      have hmt := mergeEntries_take_match blessed cs.hmatch (c.nodes v).log L_src (cs.hnodes v).1 hblSrc
        prevIdx entries hbd64 hprevMatch hincSrc
      refine ⟨⟨L_src, e_last, Or.inl hblSrc, hlastSrc, hlastTerm, by rw [hmi_nat]; exact hlenEnt⟩, ?_⟩
      intro L k e hL hk hkle he het
      -- Since `blessed' L` has `e` of term `t` at `k ≤ matchIdx.toNat ≤ L_src.length`,
      -- `hsameTerm'` gives `L.take k = L_src.take k = out.state.log.take k`!
      have hsame := hsameTerm' L L_src hL (Or.inl hblSrc) k L_src.length e e_last he hlastSrc (het.trans hlastTerm.symm)
      have hk_le_src : k ≤ L_src.length := by omega
      rw [Nat.min_eq_left hk_le_src] at hsame
      have htake_out : L.take k = out.state.log.take k := by
        rw [hsame, hlogEq]
        have h1 := congrArg (fun l => l.take k) hmt.1
        have hkm : k ≤ prevIdx.toNat + entries.length := by omega
        simpa [List.take_take, Nat.min_eq_left hkm] using h1.symm
      have hout_k : logEntryAt out.state.log k = some e :=
        logEntryAt_eq_of_take_eq (Nat.le_refl k) htake_out he
      exact Or.inr ⟨rfl, htOut.symm, hout_k, het.trans htOut.symm⟩
  -- Prove `hmatched'`
  have hmatched' : ∀ lid, (c'.nodes lid).role = .leader →
      (c'.nodes lid).matched.size = 8
      ∧ ∀ p, p < n.toNat → p.toUInt8 ≠ lid →
          ((c'.nodes lid).matched[p]!).toNat ≤ (c'.nodes lid).log.length
          ∧ ∀ k e, 1 ≤ k → k ≤ ((c'.nodes lid).matched[p]!).toNat →
              logEntryAt (c'.nodes lid).log k = some e → e.term = (c'.nodes lid).term →
              rep' (c'.nodes lid).term p.toUInt8 k e := by
    intro lid hlr
    by_cases hli : lid = i
    · subst hli
      simp only [c', stepInputCluster, updateFn_self] at hlr ⊢
      rcases handleOut_matched_effect { id := lid, nodes := n, bug := .none } (c.nodes lid) now rand inp hnb hlr with
        ⟨_, hrep0⟩ | ⟨hlS, htS, hmeq⟩ | ⟨fromNode, matchIdx, sa, hinp, hlS, htS, hlogS, hmeq⟩
      · refine ⟨by rw [hrep0]; rfl, fun p hp _ => ?_⟩
        rw [hrep0]
        have hp8 : p < 8 := Nat.lt_of_lt_of_le hp hn
        have h0 : (Array.replicate 8 (0 : UInt64))[p]! = 0 := by simp [hp8]
        rw [h0]
        exact ⟨Nat.zero_le _, fun k _ hk hle _ _ => by simp at hle; omega⟩
      · obtain ⟨hsz, hmS⟩ := cs.hmatched lid hlS
        -- Note: when `lid` stays `.leader`, `out.state.log` either equals `(c.nodes lid).log` or `(c.nodes lid).log ++ [eNew]`.
        have hlog_ext : (c.nodes lid).log.length ≤ out.state.log.length
            ∧ ∀ k, k ≤ (c.nodes lid).log.length → logEntryAt out.state.log k = logEntryAt (c.nodes lid).log k := by
          rcases handleOut_log_effect { id := lid, nodes := n, bug := .none } (c.nodes lid) now rand inp hnb with
            ⟨hlogEq, _⟩ | ⟨eNew, _, hlogEq, _, _, _, _⟩ | ⟨_, t, _, _, _, _, _, hinp2, hge2, _, _, _, _⟩
          · exact ⟨by rw [hlogEq]; exact Nat.le_refl _, fun _ _ => by rw [hlogEq]⟩
          · exact ⟨by rw [hlogEq]; simp, fun k hk => by rw [hlogEq, logEntryAt_append_singleton_lt hk]⟩
          · -- Impossible: accepted `AppendEntries` yields `.follower`, not `.leader`!
            unfold handleOut at hlr
            rw [hinp2] at hlr; dsimp only at hlr
            have hnlt : ¬(t < (c.nodes lid).term) := fun h =>
              Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp hge2) (UInt32.lt_iff_toNat_lt.mp h)
            simp only [hnlt, ↓reduceIte] at hlr
            by_cases hgt : t > (c.nodes lid).term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlr
              split at hlr
              · cases hlr
              · rw [applyCommitted_role] at hlr; cases hlr
            · simp only [hgt, ↓reduceIte] at hlr
              split at hlr
              · cases hlr
              · rw [applyCommitted_role] at hlr; cases hlr
        refine ⟨by rw [hmeq]; exact hsz, fun p hp hne => ?_⟩
        rw [hmeq, htS]
        obtain ⟨hmpLe, hmpRep⟩ := hmS p hp hne
        refine ⟨Nat.le_trans hmpLe hlog_ext.1, fun k e hk hkle he het => ?_⟩
        rw [hlog_ext.2 k (Nat.le_trans hkle hmpLe)] at he
        exact Or.inl (hmpRep k e hk hkle he het)
      · rw [hinp] at hvalid
        obtain ⟨hsz, hmS⟩ := cs.hmatched lid hlS
        obtain ⟨⟨L_src, e_last, hblS, hlastS, hltS, hmiLe⟩, harRep⟩ :=
          cs.hsentAR fromNode lid (c.nodes lid).term matchIdx sa hvalid
        have hsrc_le_lid : L_src.length ≤ (c.nodes lid).log.length :=
          (cs.hleadPref L_src L_src.length e_last lid hblS hlastS hlS hltS.symm).1
        refine ⟨by rw [hmeq, Array.size_set!]; exact hsz, fun p hp hne => ?_⟩
        rw [hmeq, htS, hlogS]
        have hp8 : p < 8 := Nat.lt_of_lt_of_le hp hn
        have hpSz : p < (c.nodes lid).matched.size := by rw [hsz]; exact hp8
        by_cases hpf : p = fromNode.toNat
        · subst hpf
          have hfn : fromNode.toNat.toUInt8 = fromNode := UInt8.ofNat_toNat
          have hget : ((c.nodes lid).matched.set! fromNode.toNat (max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx))[fromNode.toNat]! =
              max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx := by
            simp [Array.set!_eq_setIfInBounds, hpSz]
          rw [hget, hfn]
          obtain ⟨hmpLe, hmpRep⟩ := hmS fromNode.toNat hp hne
          rw [hfn] at hmpRep
          have hmax_le : (max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx).toNat ≤ (c.nodes lid).log.length := by
            by_cases hcm : (c.nodes lid).matched[fromNode.toNat]! ≤ matchIdx
            · have hme : max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx = matchIdx := by
                simp [max, hcm]
              rw [hme]; exact Nat.le_trans hmiLe hsrc_le_lid
            · have hme : max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx = (c.nodes lid).matched[fromNode.toNat]! := by
                simp [max, hcm]
              rw [hme]; exact hmpLe
          refine ⟨hmax_le, fun k e hk hkle he het => ?_⟩
          by_cases hcm : (c.nodes lid).matched[fromNode.toNat]! ≤ matchIdx
          · have hme : max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx = matchIdx := by
              simp [max, hcm]
            rw [hme] at hkle
            exact Or.inl (harRep (c.nodes lid).log k e (cs.hnodes lid).1 hk hkle he het)
          · have hme : max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx = (c.nodes lid).matched[fromNode.toNat]! := by
              simp [max, hcm]
            rw [hme] at hkle
            exact Or.inl (hmpRep k e hk hkle he het)
        · have hget : ((c.nodes lid).matched.set! fromNode.toNat (max ((c.nodes lid).matched[fromNode.toNat]!) matchIdx))[p]! =
              (c.nodes lid).matched[p]! := by
            simp [Array.getElem!_eq_getD, Array.getD, Array.set!_eq_setIfInBounds, hpSz, Ne.symm hpf]
          rw [hget]
          obtain ⟨hmpLe, hmpRep⟩ := hmS p hp hne
          exact ⟨hmpLe, fun k e hk hkle he het => Or.inl (hmpRep k e hk hkle he het)⟩
    · simp only [c', stepInputCluster, updateFn_other _ _ hli] at hlr ⊢
      obtain ⟨hsz, hmS⟩ := cs.hmatched lid hlr
      exact ⟨hsz, fun p hp hne =>
        let ⟨h1, h2⟩ := hmS p hp hne
        ⟨h1, fun k e hk hkle he het => Or.inl (h2 k e hk hkle he het)⟩⟩
  -- Prove `hcommit'`
  have hcommit' : ∀ j, 1 ≤ (c'.nodes j).commit.toNat →
      ∃ k_c e_c L_c,
        blessed' L_c
        ∧ (c'.nodes j).commit.toNat ≤ k_c
        ∧ logEntryAt L_c k_c = some e_c
        ∧ e_c.term ≤ (c'.nodes j).term
        ∧ (c'.nodes j).log.take (c'.nodes j).commit.toNat = L_c.take (c'.nodes j).commit.toNat
        ∧ HasQuorum n rep' e_c.term k_c e_c := by
    intro j hc
    by_cases hji : j = i
    · subst hji
      simp only [c', stepInputCluster, updateFn_self] at hc ⊢
      rcases handleOut_commit_effect { id := j, nodes := n, bug := .none } (c.nodes j) now rand inp hnb with
        hceq
        | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, hprev, htOut, hlogEq, hlc_gt, hceq⟩
        | ⟨fromNode, matchIdx, sa, hinp, hlS, hlr, htS, hlogS, hmeq, hcspec⟩
      · -- `out.state.commit = (c.nodes j).commit`
        rw [hceq] at hc ⊢
        obtain ⟨k_c, e_c, L_c, hblC, hle_kc, hlc_kc, hec_le, htk_j, ⟨q, hqMaj, hqRep⟩⟩ := cs.hcommit j hc
        refine ⟨k_c, e_c, L_c, Or.inl hblC, hle_kc, hlc_kc, UInt32.le_trans hec_le hterm_i_le, ?_,
          ⟨q, hqMaj, fun x hx hqx => Or.inl (hqRep x hx hqx)⟩⟩
        -- Show `out.state.log.take commit = L_c.take commit`!
        have heff2 := handleOut_log_effect { id := j, nodes := n, bug := .none } (c.nodes j) now rand inp hnb
        rcases heff2 with ⟨hlogEq, _⟩ | ⟨eNew, _, hlogEq, _, _, _, _⟩ |
          ⟨fn, t, pi, pt, lc', sa', ents, hinp2, hge2, _, hprev2, hlogEq, _⟩
        · rw [hlogEq]; exact htk_j
        · rw [hlogEq]
          have hclen : (c.nodes j).commit.toNat ≤ (c.nodes j).log.length := by
            have h1 := congrArg List.length htk_j
            have h2 := (logEntryAt_some_le_length hlc_kc).2
            simp only [List.length_take] at h1; omega
          rw [List.take_append_of_le_length hclen]; exact htk_j
        · rw [hinp2] at hvalid
          obtain ⟨L_src, L_init, e_last, hblSrc, helInit, _, htakeInit, hlastSrc, hlastTerm,
            _, hprevSrc, hincSrc, _⟩ := cs.hsentAE fn j t pi pt lc' sa' ents hvalid
          obtain ⟨hprevMatch, _, hbd64⟩ := ae_match_helpers cs (cs.hnodes j).1 hblSrc hprev2 hprevSrc hincSrc
          have hclen : (c.nodes j).commit.toNat ≤ (c.nodes j).log.length := by
            have h1 := congrArg List.length htk_j
            have h2 := (logEntryAt_some_le_length hlc_kc).2
            simp only [List.length_take] at h1; omega
          have hec_le_t : e_c.term ≤ t := UInt32.le_trans hec_le hge2
          have hsame_c : (c.nodes j).log.take (min (c.nodes j).commit.toNat L_src.length) =
              L_src.take (min (c.nodes j).commit.toNat L_src.length) := by
            have hlc_src : L_c.take (min k_c L_src.length) = L_src.take (min k_c L_src.length) := by
              by_cases hteq : e_c.term = t
              · exact cs.hsameTerm L_c L_src hblC hblSrc k_c L_src.length e_c e_last hlc_kc hlastSrc
                  (hteq.trans hlastTerm.symm)
              · have hlt : e_c.term < t := by
                  have h1 := UInt32.le_iff_toNat_le.mp hec_le_t
                  have h2 : e_c.term.toNat ≠ t.toNat := fun h => hteq (UInt32.toNat_inj.mp h)
                  exact UInt32.lt_iff_toNat_lt.mpr (by omega)
                have hinit_kc := electedLog_preserves_quorum cs ⟨q, hqMaj, hqRep⟩ rfl t L_init hlt helInit
                have hkc_le_init := (logEntryAt_some_le_length hinit_kc).2
                have hsrc_kc : logEntryAt L_src k_c = some e_c :=
                  logEntryAt_eq_of_take_eq hkc_le_init (by rw [List.take_length]; exact htakeInit.symm) hinit_kc
                have hkc_le_src := (logEntryAt_some_le_length hsrc_kc).2
                rw [Nat.min_eq_left hkc_le_src]
                exact cs.hmatch L_c L_src hblC hblSrc k_c e_c e_c hlc_kc hsrc_kc rfl
            have hle_min : min (c.nodes j).commit.toNat L_src.length ≤ min k_c L_src.length := by omega
            have hle_comm : min (c.nodes j).commit.toNat L_src.length ≤ (c.nodes j).commit.toNat := Nat.min_le_left _ _
            have h1 := congrArg (fun l => l.take (min (c.nodes j).commit.toNat L_src.length)) htk_j
            have h2 := congrArg (fun l => l.take (min (c.nodes j).commit.toNat L_src.length)) hlc_src
            simp only [List.take_take, Nat.min_eq_left hle_comm, Nat.min_eq_left hle_min] at h1 h2
            exact h1.trans h2
          have hpp := (mergeEntries_preserves_prefix (c.nodes j).log L_src pi ents (c.nodes j).commit.toNat
            hbd64 hprevMatch.2 hincSrc hclen hsame_c).1
          rw [hlogEq, hpp]; exact htk_j
      · -- Follower accepted `AppendEntries` with `lc > s.commit`
        rw [hinp] at hvalid
        obtain ⟨L_src, L_init, e_last, hblSrc, helInit, _, htakeInit, hlastSrc, hlastTerm,
          _, hprevSrc, hincSrc, hlcSpec⟩ := cs.hsentAE fromNode j t prevIdx prevTerm lc sa entries hvalid
        obtain ⟨hprevMatch, hlenEnt, hbd64⟩ := ae_match_helpers cs (cs.hnodes j).1 hblSrc hprev hprevSrc hincSrc
        have hmt := mergeEntries_take_match blessed cs.hmatch (c.nodes j).log L_src (cs.hnodes j).1 hblSrc
          prevIdx entries hbd64 hprevMatch hincSrc
        have hmi_nat : (prevIdx + entries.length.toUInt64).toNat = prevIdx.toNat + entries.length := by
          rw [UInt64.toNat_add]
          have hlen64 : entries.length.toUInt64.toNat = entries.length := by
            simp only [Nat.toUInt64, UInt64.toNat_ofNat']
            exact Nat.mod_eq_of_lt (by change entries.length < UInt64.size; omega)
          rw [hlen64, Nat.mod_eq_of_lt (by change prevIdx.toNat + entries.length < UInt64.size; omega)]
        by_cases hgt_c : (c.nodes j).commit ≤ min lc (prevIdx + entries.length.toUInt64)
        · -- `out.state.commit = min lc matchIdx`
          have hnc : out.state.commit = min lc (prevIdx + entries.length.toUInt64) := by
            rw [hceq]; simp [max, hgt_c]
          have hle_lc : out.state.commit.toNat ≤ lc.toNat := by
            rw [hnc]
            by_cases hlm : lc ≤ prevIdx + entries.length.toUInt64
            · simp [min, hlm]
            · simp only [min, hlm, ↓reduceIte]
              have : ¬(lc.toNat ≤ (prevIdx + entries.length.toUInt64).toNat) :=
                fun h => hlm (UInt64.le_iff_toNat_le.mpr h)
              omega
          have hle_mi : out.state.commit.toNat ≤ prevIdx.toNat + entries.length := by
            rw [← hmi_nat, hnc]
            by_cases hlm : lc ≤ prevIdx + entries.length.toUInt64
            · simp only [min, hlm, ↓reduceIte]; exact UInt64.le_iff_toNat_le.mp hlm
            · simp [min, hlm]
          obtain ⟨k_c, e_c, L_c, hblC, hlc_kc_le, hlc_kc, hec_le, hsrc_lc, ⟨q, hqMaj, hqRep⟩⟩ :=
            hlcSpec (Nat.le_trans hc hle_lc)
          refine ⟨k_c, e_c, L_c, Or.inl hblC, Nat.le_trans hle_lc hlc_kc_le, hlc_kc,
            by rw [htOut]; exact hec_le, ?_, ⟨q, hqMaj, fun x hx hqx => Or.inl (hqRep x hx hqx)⟩⟩
          rw [hlogEq]
          have h1 := congrArg (fun l => l.take out.state.commit.toNat) hmt.1
          have h2 := congrArg (fun l => l.take out.state.commit.toNat) hsrc_lc
          simp only [List.take_take, Nat.min_eq_left hle_mi, Nat.min_eq_left hle_lc] at h1 h2
          exact h1.trans h2
        · -- `out.state.commit = (c.nodes j).commit` (same as unchanged case!)
          have hnc : out.state.commit = (c.nodes j).commit := by
            rw [hceq]; simp [max, hgt_c]
          rw [hnc] at hc ⊢
          obtain ⟨k_c, e_c, L_c, hblC, hle_kc, hlc_kc, hec_le, htk_j, ⟨q, hqMaj, hqRep⟩⟩ := cs.hcommit j hc
          refine ⟨k_c, e_c, L_c, Or.inl hblC, hle_kc, hlc_kc, by rw [htOut]; exact UInt32.le_trans hec_le hge, ?_,
            ⟨q, hqMaj, fun x hx hqx => Or.inl (hqRep x hx hqx)⟩⟩
          have hclen : (c.nodes j).commit.toNat ≤ (c.nodes j).log.length := by
            have h1 := congrArg List.length htk_j
            have h2 := (logEntryAt_some_le_length hlc_kc).2
            simp only [List.length_take] at h1; omega
          have hec_le_t : e_c.term ≤ t := UInt32.le_trans hec_le hge
          have hsame_c : (c.nodes j).log.take (min (c.nodes j).commit.toNat L_src.length) =
              L_src.take (min (c.nodes j).commit.toNat L_src.length) := by
            have hlc_src : L_c.take (min k_c L_src.length) = L_src.take (min k_c L_src.length) := by
              by_cases hteq : e_c.term = t
              · exact cs.hsameTerm L_c L_src hblC hblSrc k_c L_src.length e_c e_last hlc_kc hlastSrc
                  (hteq.trans hlastTerm.symm)
              · have hlt : e_c.term < t := by
                  have h1 := UInt32.le_iff_toNat_le.mp hec_le_t
                  have h2 : e_c.term.toNat ≠ t.toNat := fun h => hteq (UInt32.toNat_inj.mp h)
                  exact UInt32.lt_iff_toNat_lt.mpr (by omega)
                have hinit_kc := electedLog_preserves_quorum cs ⟨q, hqMaj, hqRep⟩ rfl t L_init hlt helInit
                have hkc_le_init := (logEntryAt_some_le_length hinit_kc).2
                have hsrc_kc : logEntryAt L_src k_c = some e_c :=
                  logEntryAt_eq_of_take_eq hkc_le_init (by rw [List.take_length]; exact htakeInit.symm) hinit_kc
                have hkc_le_src := (logEntryAt_some_le_length hsrc_kc).2
                rw [Nat.min_eq_left hkc_le_src]
                exact cs.hmatch L_c L_src hblC hblSrc k_c e_c e_c hlc_kc hsrc_kc rfl
            have hle_min : min (c.nodes j).commit.toNat L_src.length ≤ min k_c L_src.length := by omega
            have hle_comm : min (c.nodes j).commit.toNat L_src.length ≤ (c.nodes j).commit.toNat := Nat.min_le_left _ _
            have h1 := congrArg (fun l => l.take (min (c.nodes j).commit.toNat L_src.length)) htk_j
            have h2 := congrArg (fun l => l.take (min (c.nodes j).commit.toNat L_src.length)) hlc_src
            simp only [List.take_take, Nat.min_eq_left hle_comm, Nat.min_eq_left hle_min] at h1 h2
            exact h1.trans h2
          have hpp := (mergeEntries_preserves_prefix (c.nodes j).log L_src prevIdx entries (c.nodes j).commit.toNat
            hbd64 hprevMatch.2 hincSrc hclen hsame_c).1
          rw [hlogEq, hpp]; exact htk_j
      · -- Leader `AppendReply`!
        rcases hcspec with hceq | ⟨hclt, hcle_last, hterm_c, hmaj_c⟩
        · rw [hceq] at hc ⊢; rw [htS, hlogS]
          obtain ⟨k_c, e_c, L_c, hblC, hle_kc, hlc_kc, hec_le, htk_j, ⟨q, hqMaj, hqRep⟩⟩ := cs.hcommit j hc
          exact ⟨k_c, e_c, L_c, Or.inl hblC, hle_kc, hlc_kc, hec_le, htk_j,
            ⟨q, hqMaj, fun x hx hqx => Or.inl (hqRep x hx hqx)⟩⟩
        · -- `out.state.commit` strictly advanced to an entry of `s.term` on a majority!
          have hlen_c : out.state.commit.toNat ≤ (c.nodes j).log.length := by
            have hbd_j : (c.nodes j).log.length < UInt64.size := by
              have := blessed_length_lt cs.hlenBd (cs.hnodes j).1
              unfold maxLogEntries at this; change _ < 2 ^ 64; omega
            have hlast_nat : (lastLogIndex (c.nodes j).log).toNat = (c.nodes j).log.length := by
              unfold lastLogIndex; simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hbd_j
            have hle' := UInt64.le_iff_toNat_le.mp hcle_last
            change out.state.commit.toNat ≤ (lastLogIndex (c.nodes j).log).toNat at hle'
            omega
          have hlt_c : out.state.commit.toNat - 1 < (c.nodes j).log.length := by
            change 1 ≤ out.state.commit.toNat at hc; omega
          have hec_eq : logEntryAt (c.nodes j).log out.state.commit.toNat =
              some ((c.nodes j).log[out.state.commit.toNat - 1]'hlt_c) := by
            have hpos : 1 ≤ out.state.commit.toNat := hc
            have hsub : (out.state.commit.toNat - 1) + 1 = out.state.commit.toNat := by omega
            conv => lhs; rw [← hsub]
            simp only [logEntryAt]
            exact List.getElem?_eq_getElem hlt_c
          let e_c := (c.nodes j).log[out.state.commit.toNat - 1]'hlt_c
          have hec_term : e_c.term = (c.nodes j).term := by
            unfold termAt at hterm_c
            rw [logAt_eq_logEntryAt, hec_eq] at hterm_c
            exact hterm_c
          refine ⟨out.state.commit.toNat, e_c, (c.nodes j).log, Or.inl (cs.hnodes j).1, Nat.le_refl _,
            hec_eq, by rw [hec_term, htS]; exact UInt32.le_refl _, by rw [hlogS], ?_⟩
          refine ⟨fun p => decide ((if p.toUInt8 == j then lastLogIndex (c.nodes j).log
              else out.state.matched[p]!) ≥ out.state.commit), ?_, ?_⟩
          · change ((List.range n.toNat).filter (fun p =>
                decide ((if p.toUInt8 == j then lastLogIndex (c.nodes j).log
                  else out.state.matched[p]!) ≥ out.state.commit))).length ≥ majority n at hmaj_c
            unfold majority at hmaj_c; omega
          · intro x hx hpx
            have hxge : (if x.toUInt8 == j then lastLogIndex (c.nodes j).log
                else out.state.matched[x]!) ≥ out.state.commit := of_decide_eq_true hpx
            by_cases hxj : x.toUInt8 = j
            · rw [hxj]
              exact Or.inr ⟨rfl, hec_term.trans htS.symm, by rw [hlogS]; exact hec_eq, hec_term.trans htS.symm⟩
            · have hne : (x.toUInt8 == j) = false := beq_false_of_ne hxj
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hxge
              have hm_le : out.state.commit.toNat ≤ (out.state.matched[x]!).toNat :=
                UInt64.le_iff_toNat_le.mp hxge
              have hres := ((hmatched' j (by simp only [c', stepInputCluster, updateFn_self]; exact hlr)).2
                x hx hxj).2 out.state.commit.toNat e_c hc
                (by simp only [c', stepInputCluster, updateFn_self]; exact hm_le)
                (by simp only [c', stepInputCluster, updateFn_self, hlogS]; exact hec_eq)
                (by simp only [c', stepInputCluster, updateFn_self, htS]; exact hec_term)
              simpa [c', stepInputCluster, updateFn_self, htS, hec_term] using hres
    · simp only [c', stepInputCluster, updateFn_other _ _ hji] at hc ⊢
      obtain ⟨k_c, e_c, L_c, hblC, hle_kc, hlc_kc, hec_le, htk_j, ⟨q, hqMaj, hqRep⟩⟩ := cs.hcommit j hc
      exact ⟨k_c, e_c, L_c, Or.inl hblC, hle_kc, hlc_kc, hec_le, htk_j,
        ⟨q, hqMaj, fun x hx hqx => Or.inl (hqRep x hx hqx)⟩⟩
  refine ⟨blessed', candLog', electedLog', rep', {
    hmatch := hmatch'
    hpref := hpref'
    hmono := hmono'
    hposTerm := hposTerm'
    hsameTerm := hsameTerm'
    hleadPref := hleadPref'
    hnodes := fun j => by
      by_cases hji : j = i
      · subst hji; simp only [stepInputCluster, updateFn_self]
        exact ⟨Or.inr rfl, by simpa [c', stepInputCluster, updateFn_self] using hstabL, htmOut⟩
      · simp only [stepInputCluster, updateFn_other _ _ hji]
        have ⟨h1, h2, h3⟩ := cs.hnodes j
        exact ⟨Or.inl h1, h2, h3⟩
    hnoReCand := hnoReCand'
    htermOrig := htermOrig'
    hlenBd := hlenBd'
    helec_bl := fun t L hel => by
      rcases hel with h1 | ⟨_, _, _, rfl⟩
      · exact Or.inl (cs.helec_bl t L h1)
      · exact Or.inl (cs.hnodes i).1
    helec_lt := fun t L hel e he => by
      rcases hel with h1 | ⟨hlr, hcr, rfl, rfl⟩
      · exact cs.helec_lt t L h1 e he
      · have hle : e.term ≤ (c.nodes i).term := (cs.hnodes i).2.2 e he
        have htermEq : out.state.term = (c.nodes i).term := by
          rcases handleOut_leader_origin { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb hlr with
            ⟨hlS, _⟩ | ⟨_, _, _, htS, _⟩
          · rw [hcr] at hlS; cases hlS
          · exact htS
        have hne : e.term ≠ out.state.term := by
          intro heq
          obtain ⟨j, hj, hjget⟩ := List.getElem_of_mem he
          have hent : logEntryAt (c.nodes i).log (j + 1) = some e := by
            simp only [logEntryAt]; rw [List.getElem?_eq_getElem hj, hjget]
          obtain ⟨lid, hlid⟩ := cs.htermOrig _ (j + 1) e (cs.hnodes i).1 hent
          rw [heq] at hlid
          exact hno_prev_elec hlr hcr lid hlid
        have hle' : e.term ≤ out.state.term := by rw [htermEq]; exact hle
        have h1 := UInt32.le_iff_toNat_le.mp hle'
        have h2 : e.term.toNat ≠ out.state.term.toNat := fun h => hne (UInt32.toNat_inj.mp h)
        exact UInt32.lt_iff_toNat_lt.mpr (by omega)
    helec_ex := fun t L hel => by
      rcases hel with h1 | ⟨hlr, _, rfl, _⟩
      · obtain ⟨lid, hlid⟩ := cs.helec_ex t L h1; exact ⟨lid, Or.inl hlid⟩
      · exact ⟨i, Or.inr ⟨rfl, hlr, rfl⟩⟩
    helec_lead := helec_lead'
    hbl_elected := hbl_elected'
    hcandLog_bl := fun t cand L hcl => by
      rcases hcl with h1 | ⟨_, _, _, rfl⟩
      · exact Or.inl (cs.hcandLog_bl t cand L h1)
      · exact Or.inr rfl
    hcandLog_pos := hcandLog_pos'
    hcandLog_func := hcandLog_func'
    hcandLog_term := fun t cand L hcl => by
      rcases hcl with h1 | ⟨rfl, _, rfl, _⟩
      · exact UInt32.le_trans (cs.hcandLog_term t cand L h1) (hterm_mono cand)
      · rw [hstab_i_term]; exact UInt32.le_refl _
    hcandLog_cur := fun cand hcr => by
      by_cases hci : cand = i
      · subst hci; simp only [stepInputCluster, updateFn_self] at hcr ⊢
        exact Or.inr ⟨rfl, hcr, rfl, rfl⟩
      · simp only [stepInputCluster, updateFn_other _ _ hci] at hcr ⊢
        exact Or.inl (cs.hcandLog_cur cand hcr)
    hsentRV := fun cand dst t ci ct hmem => by
      simp only [stepInputCluster, addSends] at hmem
      rcases hmem with hold | ⟨rfl, hnew⟩
      · obtain ⟨L, h1, h2, h3⟩ := cs.hsentRV cand dst t ci ct hold
        exact ⟨L, Or.inl h1, h2, h3⟩
      · obtain ⟨_, _, hci, hct, hcr, htOut, hlogOut⟩ := handleOut_send_requestVote
          { id := cand, nodes := n, bug := .none } (c.nodes cand) now rand inp dst t ci ct hnew
        exact ⟨out.state.log, Or.inr ⟨rfl, hcr, htOut.symm, rfl⟩, by rw [hlogOut]; exact hci.symm, by rw [hlogOut]; exact hct.symm⟩
    hsentVR := hsentVR'
    hcandVotes := hcandVotes'
    helec_quorum := helec_quorum'
    hrep_term := fun t_c v k e hr' => by
      rcases hr' with hold | ⟨rfl, rfl, _, het⟩
      · exact ⟨UInt32.le_trans (cs.hrep_term t_c v k e hold).1 (hterm_mono v),
          (cs.hrep_term t_c v k e hold).2⟩
      · exact ⟨by rw [hstab_i_term]; exact UInt32.le_refl _, het⟩
    hrep_persist := fun t_c v k e hr' => by
      rcases hr' with hold | ⟨rfl, rfl, hlogk, _⟩
      · by_cases hvi : v = i
        · subst hvi; simp only [stepInputCluster, updateFn_self]
          rcases hrep_persist_i t_c k e hold with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨t'', L'', h1, by rw [← hstab_i_term] at h2; simpa [c', stepInputCluster, updateFn_self] using h2, h3, h4⟩
        · simp only [stepInputCluster, updateFn_other _ _ hvi]
          rcases cs.hrep_persist t_c v k e hold with h1 | ⟨t'', L'', h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨t'', L'', h1, h2, Or.inl h3, h4⟩
      · left; simp only [stepInputCluster, updateFn_self]; exact hlogk
    hlead_rep := fun lid k e hlr he het => by
      by_cases hli : lid = i
      · subst hli; simp only [stepInputCluster, updateFn_self] at hlr he het ⊢
        exact Or.inr ⟨rfl, rfl, he, het⟩
      · simp only [stepInputCluster, updateFn_other _ _ hli] at hlr he het ⊢
        exact Or.inl (cs.hlead_rep lid k e hlr he het)
    hsentAE := fun src dst t pi pt lc sa entries hmem => by
      simp only [stepInputCluster, addSends] at hmem
      rcases hmem with hold | ⟨rfl, hnew⟩
      · obtain ⟨L_src, L_init, e_last, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          cs.hsentAE src dst t pi pt lc sa entries hold
        exact ⟨L_src, L_init, e_last, Or.inl h1, Or.inl h2, h3, h4, h5, h6, h7, h8, h9,
          fun hlc =>
            let ⟨k_c, e_c, L_c, hc1, hc2, hc3, hc4, hc5, ⟨q, hq1, hq2⟩⟩ := h10 hlc
            ⟨k_c, e_c, L_c, Or.inl hc1, hc2, hc3, hc4, hc5, ⟨q, hq1, fun x hx hqx => Or.inl (hq2 x hx hqx)⟩⟩⟩
      · obtain ⟨hlr, htOut, hlcOut, hprevOut, hincOut⟩ := handleOut_send_appendEntries_full
          { id := src, nodes := n, bug := .none } (c.nodes src) now rand inp dst t pi pt lc sa entries hnew
        obtain ⟨L_init, e_last, hel, hlen, htk, hlast, hlt⟩ :=
          helec_lead' src (by simp only [c', stepInputCluster, updateFn_self]; exact hlr)
        simp only [c', stepInputCluster, updateFn_self] at hel hlen htk hlast hlt
        refine ⟨out.state.log, L_init, e_last, Or.inr rfl, by rw [htOut]; exact hel, hlen, htk, hlast,
          hlt.trans htOut.symm, fun e he => by rw [htOut]; exact htmOut e he, hprevOut, hincOut, ?_⟩
        intro hlc
        have hcm := hcommit' src (by simp only [c', stepInputCluster, updateFn_self]; rw [← hlcOut]; exact hlc)
        simp only [c', stepInputCluster, updateFn_self] at hcm
        rw [← hlcOut, ← htOut] at hcm
        exact hcm
    hsentAR := hsentAR'
    hmatched := hmatched'
    hcommit := hcommit'
  }⟩

-- ============================================================================
-- Inductive step, reachability, and RAFT-3 (`leader_completeness`)
-- ============================================================================

private theorem completeInv_step {n : UInt8} (hn : n.toNat ≤ 8) {c c' : Cluster}
    (hr : Reachable n .none c) (hci : CompleteInv n c) (hs : Step n .none c c') :
    CompleteInv n c' := by
  obtain ⟨blessed, candLog, electedLog, rep, cs⟩ := hci
  cases hs with
  | input i now rand inp hi hvalid =>
      exact completeState_input hn hr i now rand inp hi hvalid cs
  | crash i _ =>
      exact ⟨blessed, candLog, electedLog, rep, completeState_crash i (reachable_stateMatchesStable hr) cs⟩
  | partialStep i now rand inp k hi hvalid =>
      obtain ⟨blessed', candLog', electedLog', rep', cs'⟩ :=
        completeState_input hn hr i now rand inp hi hvalid cs
      have hrFull : Reachable n .none (stepInputCluster n .none c i now rand inp) := by
        obtain ⟨c₀, hinit, hsteps⟩ := hr
        exact ⟨c₀, hinit, ReflTransGen.tail hsteps (Step.input i now rand inp hi hvalid)⟩
      exact ⟨blessed', candLog', electedLog', rep',
        completeState_of_partial i now rand inp k cs' (reachable_stateMatchesStable hrFull)⟩
  | torn i now rand inp k _ hvalid hk =>
      exact ⟨blessed, candLog, electedLog, rep,
        completeState_torn i now rand inp k hvalid hk (reachable_stateMatchesStable hr) cs⟩

/-- Every reachable cluster under `bug = .none` (with `n ≤ 8`) satisfies `CompleteInv`. -/
theorem reachable_completeInv {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) : CompleteInv n c := by
  obtain ⟨c₀, hinit, hsteps⟩ := h
  induction hsteps with
  | refl => exact completeInv_initial hinit
  | @tail b _ hprev hstep ih =>
      exact completeInv_step hn ⟨c₀, hinit, hprev⟩ ih hstep

-- ============================================================================
-- RAFT-3: Leader Completeness (RFC-0011)
-- ============================================================================

/-- RAFT-3 (`leader_completeness`, RFC-0011): if a node `i` in a reachable cluster under
    `bug = .none` (with `n ≤ 8`) has committed entry `e` at 1-based index `k`
    (`1 ≤ k ≤ (c.nodes i).commit.toNat`), then every leader `lid` in the same or a higher term
    (`(c.nodes i).term ≤ (c.nodes lid).term`) has `e` at index `k` in its log. -/
theorem leader_completeness {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) (i lid : NodeId) (k : Nat) (e : LogEntry)
    (hk : 1 ≤ k) (hcomm : k ≤ (c.nodes i).commit.toNat)
    (hent : logEntryAt (c.nodes i).log k = some e)
    (hlid : (c.nodes lid).role = .leader)
    (hterm : (c.nodes i).term ≤ (c.nodes lid).term) :
    logEntryAt (c.nodes lid).log k = some e := by
  obtain ⟨_, _, _, _, cs⟩ := reachable_completeInv hn h
  exact leader_completeness_of_completeState cs i lid k e hk hcomm hent hlid hterm

end Bloodline.Proofs.Raft
