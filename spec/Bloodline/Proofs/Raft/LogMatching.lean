import Bloodline.Proofs.Raft.ElectionSafety

namespace Bloodline.Proofs.Raft

open Bloodline.Engine
open Bloodline.Monitor
open Bloodline.Raft

-- ============================================================================
-- 1-based log indexing and prefix helpers
-- ============================================================================

/-- 1-based log entry lookup (`k = 0` returns `none`). -/
def logEntryAt (log : List LogEntry) (k : Nat) : Option LogEntry :=
  match k with
  | 0 => none
  | m + 1 => log[m]?

theorem logAt_eq_logEntryAt (log : List LogEntry) (idx : UInt64) :
    logAt log idx = logEntryAt log idx.toNat := by
  unfold logAt logEntryAt
  by_cases h0 : idx = 0
  · subst h0; simp
  · have hne : (idx == 0) = false := beq_false_of_ne h0
    have hpos : 0 < idx.toNat := by
      have : idx.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
      omega
    cases hn : idx.toNat with
    | zero => omega
    | succ m =>
        have hsub : (idx - 1).toNat = m := by
          rw [UInt64.toNat_sub_of_le]
          · change idx.toNat - 1 = m; omega
          · rw [UInt64.le_iff_toNat_le]; change 1 ≤ idx.toNat; omega
        simp [hne, hsub]

private theorem logEntryAt_take_of_le {L : List LogEntry} {m k : Nat} (hk : k ≤ m) :
    logEntryAt (L.take m) k = logEntryAt L k := by
  cases k with
  | zero => rfl
  | succ j =>
      simp only [logEntryAt]
      exact List.getElem?_take_of_lt (by omega)

private theorem getElem?_some_lt {α : Type} {l : List α} {k : Nat} {x : α}
    (h : l[k]? = some x) : k < l.length := by
  cases Nat.lt_or_ge k l.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

private theorem bool_or_of_not_neg {a b : Bool} (h : ¬(!(a || b) = true)) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem logEntryAt_take_of_gt {L : List LogEntry} {m k : Nat} (hk : m < k) :
    logEntryAt (L.take m) k = none := by
  cases k with
  | zero => omega
  | succ j =>
      simp only [logEntryAt]
      exact List.getElem?_eq_none (by simp; omega)

private theorem logEntryAt_some_le_length {L : List LogEntry} {k : Nat} {e : LogEntry}
    (h : logEntryAt L k = some e) : 1 ≤ k ∧ k ≤ L.length := by
  cases k with
  | zero => simp [logEntryAt] at h
  | succ j =>
      simp only [logEntryAt] at h
      have hlt : j < L.length := getElem?_some_lt h
      omega

private theorem logEntryAt_append_singleton_lt {L : List LogEntry} {e : LogEntry} {k : Nat}
    (hk : k ≤ L.length) :
    logEntryAt (L ++ [e]) k = logEntryAt L k := by
  cases k with
  | zero => rfl
  | succ j =>
      simp only [logEntryAt]
      exact List.getElem?_append_left (by omega)

private theorem logEntryAt_append_singleton_eq {L : List LogEntry} {e : LogEntry} :
    logEntryAt (L ++ [e]) (L.length + 1) = some e := by
  simp [logEntryAt]

private theorem logEntryAt_append_singleton_gt {L : List LogEntry} {e : LogEntry} {k : Nat}
    (hk : L.length + 1 < k) :
    logEntryAt (L ++ [e]) k = none := by
  cases k with
  | zero => omega
  | succ j =>
      simp only [logEntryAt]
      exact List.getElem?_eq_none (by simp; omega)

private theorem take_eq_of_take_succ_eq {L₁ L₂ : List LogEntry} {k : Nat}
    (h : L₁.take (k + 1) = L₂.take (k + 1)) :
    L₁.take k = L₂.take k := by
  have h1 : (L₁.take (k + 1)).take k = L₁.take k := by simp [List.take_take]
  have h2 : (L₂.take (k + 1)).take k = L₂.take k := by simp [List.take_take]
  rw [← h1, ← h2, h]

private theorem take_succ_eq_append {L : List LogEntry} {k : Nat} {e : LogEntry}
    (h : L[k]? = some e) :
    L.take (k + 1) = L.take k ++ [e] := by
  have hlt : k < L.length := getElem?_some_lt h
  rw [List.take_succ_eq_append_getElem hlt]
  have heq : L[k] = e := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, h])
  rw [heq]

private theorem mem_of_getElem?_eq_some {L : List LogEntry} {k : Nat} {e : LogEntry}
    (h : L[k]? = some e) : e ∈ L := by
  have hlt : k < L.length := getElem?_some_lt h
  have heq : L[k] = e := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, h])
  rw [← heq]
  exact List.getElem_mem hlt

private theorem mem_of_logEntryAt_eq_some {L : List LogEntry} {k : Nat} {e : LogEntry}
    (h : logEntryAt L k = some e) : e ∈ L := by
  cases k with
  | zero => simp [logEntryAt] at h
  | succ j => exact mem_of_getElem?_eq_some h

-- ============================================================================
-- `applyCommitted` and `applyWalRecords` log helpers
-- ============================================================================

private theorem applyCommitted_log (s : NodeState) (isLeader : Bool) :
    (applyCommitted s isLeader).1.log = s.log := by
  unfold applyCommitted
  suffices ∀ (st : NodeState) (obs : List Observation) (fuel : Nat),
      (applyCommitted.go isLeader st obs fuel).1.log = st.log from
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

private theorem applyWalRecords_append_list (p : Persistent) (a b : List WalRecord) :
    applyWalRecords p (a ++ b) = applyWalRecords (applyWalRecords p a) b := by
  simp [applyWalRecords, List.foldl_append]

private theorem applyWalRecords_hardState_only (p : Persistent) (recs : List WalRecord)
    (h : ∀ r ∈ recs, ∃ t vf, r = .hardState t vf) :
    (applyWalRecords p recs).log = p.log := by
  induction recs generalizing p with
  | nil => rfl
  | cons r rest ih =>
      obtain ⟨t, vf, rfl⟩ := h r List.mem_cons_self
      simp only [applyWalRecords, List.foldl_cons, applyWalRecord]
      exact ih { p with term := t, votedFor := vf } (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

-- ============================================================================
-- `mergeEntries`: exact log outcome and WAL prefix correspondence
-- ============================================================================

/-- Replay of the conflict-branch foldl in `mergeEntries` appends exactly `rem` onto `accLog`,
    and every prefix of the emitted `.append` records yields a prefix of `accLog ++ rem`. -/
private theorem mergeEntries_conflict_foldl (mkObs : UInt64 → LogEntry → Observation)
    (rem : List LogEntry)
    (accLog : List LogEntry) (accW : List WalRecord) (accO : List Observation) :
    let res := rem.foldl
      (fun (acc : List LogEntry × List WalRecord × List Observation) ent =>
        let nextIdx := (acc.1.length + 1).toUInt64
        (acc.1 ++ [ent],
          WalRecord.append nextIdx ent :: acc.2.1,
          mkObs nextIdx ent :: acc.2.2))
      (accLog, accW, accO)
    res.1 = accLog ++ rem
      ∧ ∃ appends : List WalRecord,
          res.2.1.reverse = accW.reverse ++ appends
          ∧ (∀ p : Persistent, p.log = accLog → (applyWalRecords p appends).log = accLog ++ rem)
          ∧ (∀ (p : Persistent) (k : Nat), p.log = accLog →
              ∃ m, (applyWalRecords p (appends.take k)).log = (accLog ++ rem).take m) := by
  induction rem generalizing accLog accW accO with
  | nil =>
      refine ⟨by simp, [], by simp, fun p hp => by simp [applyWalRecords, hp],
        fun p k hp => ⟨accLog.length, by simp [applyWalRecords, hp]⟩⟩
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have h := ih (accLog ++ [e])
        (WalRecord.append (accLog.length + 1).toUInt64 e :: accW)
        (mkObs (accLog.length + 1).toUInt64 e :: accO)
      obtain ⟨hlog, appends, hrev, hfull, hpref⟩ := h
      refine ⟨by rw [hlog, List.append_assoc]; rfl,
        WalRecord.append (accLog.length + 1).toUInt64 e :: appends, ?_, ?_, ?_⟩
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hrev
        exact hrev
      · intro p hp
        simp only [applyWalRecords, List.foldl_cons, applyWalRecord]
        have hf := hfull { p with log := p.log ++ [e] } (by simp [hp])
        unfold applyWalRecords at hf
        rw [hf, List.append_assoc]; rfl
      · intro p k hp
        cases k with
        | zero =>
            exact ⟨accLog.length, by simp [applyWalRecords, hp]⟩
        | succ k' =>
            simp only [List.take_succ_cons, applyWalRecords, List.foldl_cons, applyWalRecord]
            obtain ⟨m, hm⟩ := hpref { p with log := p.log ++ [e] } k' (by simp [hp])
            unfold applyWalRecords at hm
            exact ⟨m, by rw [hm, List.append_assoc]; rfl⟩

/-- Combined correctness of `mergeEntries` for both full replay and torn prefixes,
    and proving the resulting log is either `log` itself or `L_src.take (prevIndex.toNat + incoming.length)`. -/
private theorem mergeEntries_spec
    (blessed : List LogEntry → Prop)
    (hmatch : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
      ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
        e₁.term = e₂.term → L₁.take k = L₂.take k)
    (log L_src : List LogEntry) (hblLog : blessed log) (hblSrc : blessed L_src)
    (prevIndex : UInt64) (incoming : List LogEntry)
    (hbound : prevIndex.toNat + incoming.length + 1 < UInt64.size)
    (hprev : log.take prevIndex.toNat = L_src.take prevIndex.toNat ∧ prevIndex.toNat ≤ L_src.length)
    (hinc : ∀ off e, incoming[off]? = some e → L_src[prevIndex.toNat + off]? = some e) :
    let res := mergeEntries log prevIndex incoming
    (res.1 = log ∨ res.1 = L_src.take (prevIndex.toNat + incoming.length))
      ∧ (∀ p : Persistent, p.log = log → (applyWalRecords p res.2.1).log = res.1)
      ∧ (∀ (p : Persistent) (k : Nat), p.log = log →
          (∃ m, (applyWalRecords p (res.2.1.take k)).log = log.take m)
            ∨ (∃ m, (applyWalRecords p (res.2.1.take k)).log = res.1.take m)) := by
  unfold mergeEntries
  suffices ∀ (rem : List LogEntry) (curLog : List LogEntry) (idx : UInt64)
      (walRev : List WalRecord) (obsRev : List Observation) (didAppend : Bool),
      1 ≤ idx.toNat →
      idx.toNat - 1 + rem.length + 1 < UInt64.size →
      idx.toNat - 1 ≤ L_src.length →
      (curLog = log ∨ curLog = L_src.take (idx.toNat - 1)) →
      curLog.take (idx.toNat - 1) = L_src.take (idx.toNat - 1) →
      (∀ off e, rem[off]? = some e → L_src[idx.toNat - 1 + off]? = some e) →
      (walRev = [] ∧ curLog = log ∨ idx.toNat - 1 = curLog.length) →
      (∀ p : Persistent, p.log = log → (applyWalRecords p walRev.reverse).log = curLog) →
      (∀ (p : Persistent) (k : Nat), p.log = log →
        (∃ m, (applyWalRecords p (walRev.reverse.take k)).log = log.take m)
          ∨ (∃ m, (applyWalRecords p (walRev.reverse.take k)).log = curLog.take m)) →
      let res := mergeEntries.go curLog idx rem walRev obsRev didAppend
      (res.1 = log ∨ res.1 = L_src.take (idx.toNat - 1 + rem.length))
        ∧ (∀ p : Persistent, p.log = log → (applyWalRecords p res.2.1).log = res.1)
        ∧ (∀ (p : Persistent) (k : Nat), p.log = log →
            (∃ m, (applyWalRecords p (res.2.1.take k)).log = log.take m)
              ∨ (∃ m, (applyWalRecords p (res.2.1.take k)).log = res.1.take m)) by
    have hidx1 : (prevIndex + 1).toNat = prevIndex.toNat + 1 := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by change prevIndex.toNat + 1 < UInt64.size; omega)]
    have hsub : (prevIndex + 1).toNat - 1 = prevIndex.toNat := by omega
    have h := this incoming log (prevIndex + 1) [] [] false
      (by omega) (by rw [hsub]; exact hbound) (by rw [hsub]; exact hprev.2)
      (Or.inl rfl) (by rw [hsub]; exact hprev.1)
      (by rw [hsub]; exact hinc) (Or.inl ⟨rfl, rfl⟩)
      (fun p hp => by simp [applyWalRecords, hp])
      (fun p k hp => Or.inl ⟨log.length, by simp [applyWalRecords, hp]⟩)
    rw [hsub] at h
    exact h
  intro rem
  induction rem with
  | nil =>
      intro curLog idx walRev obsRev didAppend _ _ _ hcur _ _ _ hwalFull hwalPref
      simp only [mergeEntries.go, List.length_nil, Nat.add_zero]
      exact ⟨hcur, hwalFull, hwalPref⟩
  | cons e rest ih =>
      intro curLog idx walRev obsRev didAppend hidx1 hbd hleSrc hcur htake hrem hwalShape hwalFull hwalPref
      have hsrc_e : L_src[idx.toNat - 1]? = some e := by
        simpa using hrem 0 e rfl
      have hsrc_lt : idx.toNat - 1 < L_src.length := getElem?_some_lt hsrc_e
      have hidx_succ : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by simp at hbd; change idx.toNat + 1 < UInt64.size; omega)]
      have hidx_sub : (idx - 1).toNat = idx.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le]
        · rfl
        · rw [UInt64.le_iff_toNat_le]; exact hidx1
      unfold mergeEntries.go
      dsimp only
      rw [logAt_eq_logEntryAt]
      cases hlook : logEntryAt curLog idx.toNat with
      | some existing =>
          -- Since `logEntryAt curLog idx.toNat = some existing`, `idx.toNat - 1 < curLog.length`.
          -- Therefore `walRev` must be `[]` and `curLog = log`!
          have hcur_len : idx.toNat ≤ curLog.length := (logEntryAt_some_le_length hlook).2
          have hwalNil : walRev = [] ∧ curLog = log := by
            rcases hwalShape with h | hlen
            · exact h
            · omega
          obtain ⟨rfl, rfl⟩ := hwalNil
          by_cases hteq : (existing.term == e.term) = true
          · simp only [hteq, ↓reduceIte]
            have hteq' : existing.term = e.term := eq_of_beq hteq
            have hsrc_entry : logEntryAt L_src idx.toNat = some e := by
              cases hidx : idx.toNat with
              | zero => omega
              | succ m =>
                  simp only [logEntryAt]
                  rw [hidx] at hsrc_e
                  simpa using hsrc_e
            have htake_next : curLog.take idx.toNat = L_src.take idx.toNat :=
              hmatch curLog L_src hblLog hblSrc idx.toNat existing e hlook hsrc_entry hteq'
            have hres := ih curLog (idx + 1) [] obsRev didAppend
              (by omega)
              (by rw [hidx_succ]; simp at hbd ⊢; omega)
              (by rw [hidx_succ]; omega)
              (Or.inl rfl)
              (by rw [hidx_succ]; simpa using htake_next)
              (by
                intro off e' hoff
                rw [hidx_succ]
                have heqIdx : idx.toNat - 1 + (off + 1) = idx.toNat + off := by omega
                have hstep := hrem (off + 1) e' (by simpa using hoff)
                rw [heqIdx] at hstep
                simpa using hstep)
              (Or.inl ⟨rfl, rfl⟩)
              hwalFull hwalPref
            have hlenEq : (idx + 1).toNat - 1 + rest.length = idx.toNat - 1 + (e :: rest).length := by
              rw [hidx_succ]; simp; omega
            rw [hlenEq] at hres
            exact hres
          · -- Conflict branch! `walRev = []`, `curLog = log`, truncate to `idx - 1` then append `e :: rest`.
            simp only [hteq, Bool.false_eq_true, ↓reduceIte]
            have hfold := mergeEntries_conflict_foldl
              (fun nextIdx ent => obsEntryAppended ent.term nextIdx (entryDigest ent))
              (e :: rest)
              (curLog.take (idx - 1).toNat)
              [WalRecord.truncate idx]
              (obsLogTruncated idx :: obsRev)
            obtain ⟨hlogEq, appends, hrevEq, hfullApp, hprefApp⟩ := hfold
            -- Show `curLog.take (idx - 1).toNat ++ (e :: rest) = L_src.take (idx.toNat - 1 + (e :: rest).length)`
            have hfinalEq : curLog.take (idx - 1).toNat ++ (e :: rest) =
                L_src.take (idx.toNat - 1 + (e :: rest).length) := by
              rw [hidx_sub, htake]
              have hremAll : ∀ (l : List LogEntry) (pos : Nat),
                  pos ≤ L_src.length →
                  (∀ off x, l[off]? = some x → L_src[pos + off]? = some x) →
                  L_src.take pos ++ l = L_src.take (pos + l.length) := by
                intro l
                induction l with
                | nil => intro pos _ _; simp
                | cons x xs ihL =>
                    intro pos hpos hx
                    have hx0 : L_src[pos]? = some x := by simpa using hx 0 x rfl
                    have hposLt : pos < L_src.length := getElem?_some_lt hx0
                    have hstep := ihL (pos + 1) (by omega) (fun off y hy => by
                      have := hx (off + 1) y (by simpa using hy)
                      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
                    rw [take_succ_eq_append hx0] at hstep
                    rw [List.append_assoc, List.singleton_append] at hstep
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
              exact hremAll (e :: rest) (idx.toNat - 1) hleSrc hrem
            refine ⟨Or.inr (hlogEq.trans hfinalEq), ?_, ?_⟩
            · intro p hp
              rw [hrevEq]
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
                applyWalRecords, List.foldl_cons, applyWalRecord]
              have hne0 : (idx == 0) = false := beq_false_of_ne (by
                intro h0; rw [h0] at hidx1; simp at hidx1)
              simp only [hne0, Bool.false_eq_true, ↓reduceIte]
              have hf := hfullApp { p with log := p.log.take (idx - 1).toNat } (by simp [hp])
              unfold applyWalRecords at hf
              simp only [List.foldl_cons] at hlogEq
              rw [hlogEq]
              exact hf
            · intro p k hp
              rw [hrevEq]
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
              cases k with
              | zero =>
                  exact Or.inl ⟨curLog.length, by simp [applyWalRecords, hp]⟩
              | succ k' =>
                  simp only [List.take_succ_cons, applyWalRecords, List.foldl_cons, applyWalRecord]
                  have hne0 : (idx == 0) = false := beq_false_of_ne (by
                    intro h0; rw [h0] at hidx1; simp at hidx1)
                  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨m, hm⟩ := hprefApp { p with log := p.log.take (idx - 1).toNat } k' (by simp [hp])
                  unfold applyWalRecords at hm
                  simp only [List.foldl_cons] at hlogEq
                  exact Or.inr ⟨m, by rw [hlogEq]; exact hm⟩
      | none =>
          -- `logEntryAt curLog idx.toNat = none`, so `curLog.length ≤ idx.toNat - 1`.
          -- Since `curLog.take (idx.toNat - 1) = L_src.take (idx.toNat - 1)` and `idx.toNat - 1 ≤ L_src.length`,
          -- `curLog.length = idx.toNat - 1` and `curLog = L_src.take (idx.toNat - 1)`!
          have hcur_le : curLog.length ≤ idx.toNat - 1 := by
            cases hidx : idx.toNat with
            | zero => omega
            | succ m =>
                rw [hidx] at hlook
                simp only [logEntryAt] at hlook
                cases Nat.lt_or_ge m curLog.length with
                | inl hlt => rw [List.getElem?_eq_getElem hlt] at hlook; cases hlook
                | inr hge => omega
          have hcur_eq : curLog = L_src.take (idx.toNat - 1) := by
            have h1 : curLog.take (idx.toNat - 1) = curLog := List.take_of_length_le hcur_le
            rw [← h1, htake]
          have hnext_eq : curLog ++ [e] = L_src.take idx.toNat := by
            rw [hcur_eq]
            have hsucc : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hsucc, take_succ_eq_append hsrc_e]
            simp
          have hnext_len : (curLog ++ [e]).length = idx.toNat := by
            rw [hnext_eq, List.length_take]
            omega
          have hres := ih (curLog ++ [e]) (idx + 1)
            (WalRecord.append idx e :: walRev)
            (obsEntryAppended e.term idx (entryDigest e) :: obsRev)
            true
            (by omega)
            (by rw [hidx_succ]; simp at hbd ⊢; omega)
            (by rw [hidx_succ]; omega)
            (Or.inr (by rw [hidx_succ]; simpa using hnext_eq))
            (by rw [hidx_succ]; simp [hnext_eq, List.take_take])
            (by
              intro off e' hoff
              rw [hidx_succ]
              have heqIdx : idx.toNat - 1 + (off + 1) = idx.toNat + off := by omega
              have hstep := hrem (off + 1) e' (by simpa using hoff)
              rw [heqIdx] at hstep
              simpa using hstep)
            (Or.inr (by rw [hidx_succ, hnext_len]; omega))
            (fun p hp => by
              rw [List.reverse_cons, applyWalRecords_append_list]
              simp only [applyWalRecords, List.foldl_cons, List.foldl_nil, applyWalRecord]
              have hf := hwalFull p hp
              unfold applyWalRecords at hf
              rw [hf])
            (fun p k hp => by
              rw [List.reverse_cons]
              by_cases hkle : k ≤ walRev.reverse.length
              · rw [List.take_append_of_le_length hkle]
                rcases hwalPref p k hp with ⟨m, hm⟩ | ⟨m, hm⟩
                · exact Or.inl ⟨m, hm⟩
                · right
                  refine ⟨min m curLog.length, ?_⟩
                  rw [hm]
                  by_cases hmle : m ≤ curLog.length
                  · rw [Nat.min_eq_left hmle, List.take_append_of_le_length hmle]
                  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
                      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              · have htakeAll : (walRev.reverse ++ [WalRecord.append idx e]).take k =
                    walRev.reverse ++ [WalRecord.append idx e] :=
                  List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
                rw [htakeAll, applyWalRecords_append_list]
                simp only [applyWalRecords, List.foldl_cons, List.foldl_nil, applyWalRecord]
                have hf := hwalFull p hp
                unfold applyWalRecords at hf
                rw [hf]
                exact Or.inr ⟨(curLog ++ [e]).length, List.take_length.symm⟩)
          have hlenEq : (idx + 1).toNat - 1 + rest.length = idx.toNat - 1 + (e :: rest).length := by
            rw [hidx_succ]; simp; omega
          rw [hlenEq] at hres
          exact hres

-- ============================================================================
-- Handler structural lemmas for log updates and sent `AppendEntries`
-- ============================================================================

/-- Classification of how `handleOut` modifies `log` and `walOps` for any non-boot input. -/
private theorem handleOut_log_effect (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (hnb : ∀ recs, inp ≠ .boot recs) :
    let out := handleOut cfg s now rand inp
    -- Case 1: log unchanged, walOps has only HardState records
    (out.state.log = s.log ∧ ∀ r ∈ out.walOps, ∃ t vf, r = .hardState t vf)
    -- Case 2: leader appends one entry of term `s.term` (either `voteReply` election or `request` write)
    ∨ (∃ e : LogEntry,
        e.term = s.term
        ∧ out.state.log = s.log ++ [e]
        ∧ out.state.role = .leader
        ∧ out.state.term = s.term
        ∧ out.walOps = [.append (s.log.length + 1).toUInt64 e]
        ∧ ((s.role = .candidate ∧ inp = .msg (match inp with | .msg fn _ => fn | _ => 0) (.voteReply s.term true))
            ∨ (s.role = .leader ∧ s.log.length < maxLogEntries)))
    -- Case 3: follower merges incoming `AppendEntries`
    ∨ (∃ fromNode t prevIdx prevTerm lc sa entries,
        inp = .msg fromNode (.appendEntries t prevIdx prevTerm lc sa entries)
        ∧ s.term ≤ t
        ∧ out.state.term = t
        ∧ (prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm)
        ∧ out.state.log = (mergeEntries s.log prevIdx entries).1
        ∧ (out.walOps = (mergeEntries s.log prevIdx entries).2.1
            ∨ out.walOps = WalRecord.hardState t none :: (mergeEntries s.log prevIdx entries).2.1)) := by
  unfold handleOut
  cases inp with
  | boot recs => exact absurd rfl (hnb recs)
  | timer tid =>
      dsimp only
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte]
        by_cases hskip : (s.role == .leader || s.term == 0xFFFFFFFF) = true
        · simp only [hskip, ↓reduceIte]
          exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl ⟨trivial, fun r hr => by
            simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
      · simp only [hte, Bool.false_eq_true, ↓reduceIte]
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte]
          split <;> exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
  | request reqId arg =>
      dsimp only
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte]
        exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
        have hle : s.role = .leader := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
        by_cases hrd : ((arg &&& 1) == 1) = true
        · simp only [hrd, ↓reduceIte]
          split <;> exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : s.log.length ≥ maxLogEntries
          · simp only [hcap, ↓reduceIte]
            exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
          · simp only [hcap, ↓reduceIte]
            exact Or.inr (Or.inl ⟨{ term := s.term, id := reqId, arg }, rfl, rfl, hle, trivial, rfl,
              Or.inr ⟨hle, by omega⟩⟩)
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only
          cases s.lastLeaderContact <;> dsimp only <;>
          · split
            · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
            · split
              · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
                  split
                  · split
                    · exact Or.inl ⟨rfl, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
                    · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
                  · exact Or.inl ⟨rfl, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
                · simp only [hgt, ↓reduceIte]
                  split
                  · split
                    · exact Or.inl ⟨rfl, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
                    · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
                  · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩
      | voteReply term granted =>
          dsimp only
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
            exact Or.inl ⟨trivial, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
          · simp only [hgt, ↓reduceIte]
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte]
              exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
            · simp only [hign, Bool.false_eq_true, ↓reduceIte]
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
              · simp only [hmaj, ↓reduceIte]
                have hidx : lastLogIndex s.log + 1 = (s.log.length + 1).toUInt64 := by
                  unfold lastLogIndex
                  simp [UInt64.ofNat_add]
                exact Or.inr (Or.inl ⟨{ term := s.term, id := noopId, arg := 0 }, rfl, rfl, trivial, trivial,
                  by rw [hidx], Or.inl ⟨hcandS, by rw [htermS, hgrS]⟩⟩)
              · simp only [hmaj, ↓reduceIte]
                exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries =>
          dsimp only
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte]
            exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
          · simp only [hlt, ↓reduceIte]
            have hge : s.term ≤ term := by
              rw [UInt32.le_iff_toNat_le]
              have : ¬(term.toNat < s.term.toNat) := fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
              omega
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
              by_cases hok : (!(prevIndex == 0 || Option.map (fun x => x.term) (logAt s.log prevIndex) == some prevTerm)) = true
              · simp only [hok, ↓reduceIte]
                exact Or.inl ⟨trivial, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                have hprev : prevIndex = 0 ∨ (logAt s.log prevIndex).map (·.term) = some prevTerm := by
                  rcases bool_or_of_not_neg hok with h0 | hm
                  · exact Or.inl (eq_of_beq h0)
                  · exact Or.inr (eq_of_beq hm)
                refine Or.inr (Or.inr ⟨fromNode, term, prevIndex, prevTerm, leaderCommit, sentAt, entries,
                  rfl, hge, ?_, hprev, ?_, Or.inr (by simp)⟩)
                · exact (applyCommitted_term_vf _ false).1
                · exact applyCommitted_log _ false
            · simp only [hgt, ↓reduceIte]
              have hteq : term = s.term := by
                have h1 : s.term.toNat ≤ term.toNat := UInt32.le_iff_toNat_le.mp hge
                have h2 : ¬(s.term.toNat < term.toNat) := fun h => hgt (UInt32.lt_iff_toNat_lt.mpr h)
                exact UInt32.toNat_inj.mp (by omega)
              by_cases hok : (!(prevIndex == 0 || Option.map (fun x => x.term) (logAt s.log prevIndex) == some prevTerm)) = true
              · simp only [hok, ↓reduceIte]
                exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                have hprev : prevIndex = 0 ∨ (logAt s.log prevIndex).map (·.term) = some prevTerm := by
                  rcases bool_or_of_not_neg hok with h0 | hm
                  · exact Or.inl (eq_of_beq h0)
                  · exact Or.inr (eq_of_beq hm)
                refine Or.inr (Or.inr ⟨fromNode, term, prevIndex, prevTerm, leaderCommit, sentAt, entries,
                  rfl, hge, ?_, hprev, ?_, Or.inl (by simp)⟩)
                · rw [hteq]; exact (applyCommitted_term_vf _ false).1
                · exact applyCommitted_log _ false
      | appendReply term ok matchIdx sentAt =>
          dsimp only
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown]
            exact Or.inl ⟨trivial, fun r hr => by simp only [List.mem_singleton] at hr; exact ⟨_, _, hr⟩⟩
          · simp only [hgt, ↓reduceIte]
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte]
              exact Or.inl ⟨trivial, fun r hr => by cases hr⟩
            · simp only [hign, Bool.false_eq_true, ↓reduceIte]
              split
              · exact Or.inl ⟨applyCommitted_log _ true, fun r hr => by cases hr⟩
              · exact Or.inl ⟨rfl, fun r hr => by cases hr⟩

/-- Every `AppendEntries` emitted by `buildAppendEntries st now p` is either empty
    or a valid slice of `st.log` matching `prevIndex`/`prevTerm`. -/
private theorem buildAppendEntries_spec (st : NodeState) (now : UInt64) (p : NodeId)
    {t : UInt32} {prevIdx : UInt64} {prevTerm : UInt32} {lc sa : UInt64} {entries : List LogEntry}
    (heq : buildAppendEntries st now p = .appendEntries t prevIdx prevTerm lc sa entries) :
    t = st.term
      ∧ (entries = []
          ∨ ((prevIdx = 0 ∨ (logAt st.log prevIdx).map (·.term) = some prevTerm)
              ∧ ∀ off e, entries[off]? = some e → st.log[prevIdx.toNat + off]? = some e)) := by
  unfold buildAppendEntries at heq
  dsimp only at heq
  cases heq
  refine ⟨rfl, ?_⟩
  let ni := st.nextIdx[p.toNat]!
  have hpos : (if ni > 0 then (ni - 1).toNat else 0) = (if ni > 0 then ni - 1 else 0).toNat := by
    split <;> rfl
  change ((st.log.drop (if ni > 0 then (ni - 1).toNat else 0)).take maxEntries = [])
    ∨ (((if ni > 0 then ni - 1 else 0) = 0 ∨ (logAt st.log (if ni > 0 then ni - 1 else 0)).map (·.term) = some (termAt st.log (if ni > 0 then ni - 1 else 0)))
        ∧ ∀ off e, ((st.log.drop (if ni > 0 then (ni - 1).toNat else 0)).take maxEntries)[off]? = some e →
            st.log[(if ni > 0 then ni - 1 else 0).toNat + off]? = some e)
  rw [hpos]
  generalize (if ni > 0 then ni - 1 else 0) = pi
  by_cases hge : st.log.length ≤ pi.toNat
  · left
    simp [List.drop_eq_nil_of_le hge]
  · right
    refine ⟨?_, ?_⟩
    · by_cases h0 : pi = 0
      · exact Or.inl h0
      · right
        rw [logAt_eq_logEntryAt]
        have hposPi : 0 < pi.toNat := by
          have : pi.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
          omega
        cases hpi : pi.toNat with
        | zero => omega
        | succ m =>
            have hlt : m < st.log.length := by omega
            simp only [logEntryAt, termAt, logAt_eq_logEntryAt, hpi, List.getElem?_eq_getElem hlt]
            rfl
    · intro off e hoff
      have hlt : off < maxEntries := by
        cases Nat.lt_or_ge off maxEntries with
        | inl h => exact h
        | inr hgeOff =>
            rw [List.getElem?_eq_none (by simp; omega)] at hoff
            cases hoff
      rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at hoff
      exact hoff

/-- Every `AppendEntries` in `(handleOut cfg s now rand inp).sends` comes from `buildAppendEntries`
    on `out.state` (whose log is `out.state.log` and term is `out.state.term`). -/
private theorem handleOut_send_appendEntries (cfg : Params) (s : NodeState) (now : UInt64)
    (rand : Nat → Nat) (inp : Input)
    (dst : NodeId) (t : UInt32) (prevIdx : UInt64) (prevTerm : UInt32)
    (lc sa : UInt64) (entries : List LogEntry)
    (hmem : (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
      (handleOut cfg s now rand inp).sends) :
    let out := handleOut cfg s now rand inp
    t = out.state.term
      ∧ (entries = []
          ∨ ((prevIdx = 0 ∨ (logAt out.state.log prevIdx).map (·.term) = some prevTerm)
              ∧ ∀ off e, entries[off]? = some e → out.state.log[prevIdx.toNat + off]? = some e)) := by
  unfold handleOut at hmem ⊢
  cases inp with
  | boot _ => simp at hmem
  | timer tid =>
      dsimp only at hmem ⊢
      by_cases hte : (tid == timerElection) = true
      · simp only [hte, ↓reduceIte] at hmem
        split at hmem
        · simp at hmem
        · simp only [List.mem_map] at hmem
          obtain ⟨_, _, heq⟩ := hmem; cases heq
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        by_cases hhb : (tid == timerHeartbeat) = true
        · simp only [hhb, ↓reduceIte] at hmem ⊢
          by_cases hnl : (s.role != .leader) = true
          · simp only [hnl, ↓reduceIte] at hmem; simp at hmem
          · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
            simp only [List.mem_map] at hmem
            obtain ⟨p, _, heq⟩ := hmem
            have hm : buildAppendEntries s now p = .appendEntries t prevIdx prevTerm lc sa entries :=
              (Prod.mk.inj heq).2
            exact buildAppendEntries_spec s now p hm
        · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hmem; simp at hmem
  | request reqId arg =>
      dsimp only at hmem ⊢
      by_cases hnl : (s.role != .leader) = true
      · simp only [hnl, ↓reduceIte] at hmem; simp at hmem
      · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        by_cases hrd : ((arg &&& 1) == 1) = true
        · simp only [hrd, ↓reduceIte] at hmem
          split at hmem <;> simp at hmem
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          by_cases hcap : s.log.length ≥ maxLogEntries
          · simp only [hcap, ↓reduceIte] at hmem; simp at hmem
          · simp only [hcap, ↓reduceIte] at hmem ⊢
            simp only [List.mem_map] at hmem
            obtain ⟨p, _, heq⟩ := hmem
            have hm := (Prod.mk.inj heq).2
            exact buildAppendEntries_spec _ now p hm
  | msg fromNode m =>
      cases m with
      | requestVote term candLastIdx candLastTerm =>
          dsimp only at hmem
          cases hlc : s.lastLeaderContact <;> simp only [hlc] at hmem <;>
          · split at hmem
            · simp at hmem
            · split at hmem
              · simp at hmem
              · by_cases hgt : term > s.term
                · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem
                  split at hmem <;> simp at hmem
                · simp only [hgt, ↓reduceIte] at hmem
                  split at hmem <;> simp at hmem
      | voteReply term granted =>
          dsimp only at hmem ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem; simp at hmem
          · simp only [hgt, ↓reduceIte] at hmem ⊢
            by_cases hign : (s.role != .candidate || term != s.term || !granted) = true
            · simp only [hign, ↓reduceIte] at hmem; simp at hmem
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
              by_cases hmaj : popcount8 (setBit8 s.votes fromNode) ≥ majority cfg.nodes
              · simp only [hmaj, ↓reduceIte] at hmem ⊢
                simp only [List.mem_map] at hmem
                obtain ⟨p, _, heq⟩ := hmem
                have hm := (Prod.mk.inj heq).2
                exact buildAppendEntries_spec _ now p hm
              · simp only [hmaj, ↓reduceIte] at hmem; simp at hmem
      | appendEntries term prevIndex prevTerm leaderCommit sentAt entries' =>
          dsimp only at hmem
          by_cases hlt : term < s.term
          · simp only [hlt, ↓reduceIte] at hmem; simp at hmem
          · simp only [hlt, ↓reduceIte] at hmem
            by_cases hgt : term > s.term
            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem
              split at hmem <;> simp at hmem
            · simp only [hgt, ↓reduceIte] at hmem
              split at hmem <;> simp at hmem
      | appendReply term ok matchIdx sentAt =>
          dsimp only at hmem ⊢
          by_cases hgt : term > s.term
          · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hmem; simp at hmem
          · simp only [hgt, ↓reduceIte] at hmem ⊢
            by_cases hign : (s.role != .leader || term != s.term) = true
            · simp only [hign, ↓reduceIte] at hmem; simp at hmem
            · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
              by_cases hok : ok = true
              · simp only [hok, ↓reduceIte] at hmem ⊢
                have hspec : ∀ (p : Prop) [Decidable p] (st : NodeState),
                    (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
                      (if p then [(fromNode, buildAppendEntries st now fromNode)] else []) →
                    t = st.term
                      ∧ (entries = []
                          ∨ ((prevIdx = 0 ∨ (logAt st.log prevIdx).map (·.term) = some prevTerm)
                              ∧ ∀ off e, entries[off]? = some e → st.log[prevIdx.toNat + off]? = some e)) := by
                  intro p _ st hm'
                  by_cases hp : p
                  · simp only [hp, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm'
                    exact buildAppendEntries_spec st now fromNode hm'.2.symm
                  · simp only [hp, ↓reduceIte, List.not_mem_nil] at hm'
                exact hspec _ _ hmem
              · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
                have hspec : ∀ (p : Prop) [Decidable p] (st : NodeState),
                    (dst, Message.appendEntries t prevIdx prevTerm lc sa entries) ∈
                      (if p then [(fromNode, buildAppendEntries st now fromNode)] else []) →
                    st.term = s.term → st.log = s.log →
                    t = s.term
                      ∧ (entries = []
                          ∨ ((prevIdx = 0 ∨ (logAt s.log prevIdx).map (·.term) = some prevTerm)
                              ∧ ∀ off e, entries[off]? = some e → s.log[prevIdx.toNat + off]? = some e)) := by
                  intro p _ st hm' hstT hstL
                  rw [← hstT, ← hstL]
                  by_cases hp : p
                  · simp only [hp, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm'
                    exact buildAppendEntries_spec st now fromNode hm'.2.symm
                  · simp only [hp, ↓reduceIte, List.not_mem_nil] at hm'
                exact hspec _ _ hmem rfl rfl

-- ============================================================================
-- Inductive Log-Matching Invariant across `input`, `crash`, `partialStep`, `torn`
-- ============================================================================

/-- Combined log-matching invariant over a Raft cluster (for `bug = .none`, `n ≤ 8`). -/
def LogInv (_n : UInt8) (c : Cluster) : Prop :=
  ∃ blessed : List LogEntry → Prop,
    -- (1) Pairwise log matching across all blessed logs
    (∀ L₁ L₂, blessed L₁ → blessed L₂ →
      ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
        e₁.term = e₂.term → L₁.take k = L₂.take k)
    -- (2) Prefix-closed
    ∧ (∀ L m, blessed L → blessed (L.take m))
    -- (3) Any entry with a current leader's term is a prefix of that leader's log
    ∧ (∀ L k e lid, blessed L → logEntryAt L k = some e →
        (c.nodes lid).role = .leader → (c.nodes lid).term = e.term →
        k ≤ (c.nodes lid).log.length ∧ L.take k = (c.nodes lid).log.take k)
    -- (4) Every node's in-memory log is blessed, matches its stable log, and has entry terms ≤ node term
    ∧ (∀ i, blessed (c.nodes i).log ∧ (c.stable i).log = (c.nodes i).log
        ∧ (∀ e ∈ (c.nodes i).log, e.term ≤ (c.nodes i).term))
    -- (5) Every sent `AppendEntries` is either empty or a slice of a blessed log
    ∧ (∀ src dst t prevIdx prevTerm lc sa entries,
        c.sent { src, dst, msg := .appendEntries t prevIdx prevTerm lc sa entries } →
        entries = []
          ∨ (∃ L, blessed L
              ∧ (∀ e ∈ L, e.term ≤ t)
              ∧ (prevIdx = 0 ∨ (logAt L prevIdx).map (·.term) = some prevTerm)
              ∧ (∀ off e, entries[off]? = some e → L[prevIdx.toNat + off]? = some e)))
    -- (6) Once elected in term `t`, node `i` has `t ≤ stable.term` and is never a `.candidate` in term `t`
    ∧ (∀ t i, c.elected t i →
        t ≤ (c.stable i).term ∧ ¬((c.nodes i).role = .candidate ∧ (c.nodes i).term = t))
    -- (7) Every entry in a blessed log has an elected leader for its term
    ∧ (∀ L k e, blessed L → logEntryAt L k = some e → ∃ lid, c.elected e.term lid)
    -- (8) Entries at index ≥ `maxLogEntries` have `j - maxLogEntries ≤ e.term.toNat` (bounds log length < 2^63)
    ∧ (∀ L j e, blessed L → L[j]? = some e → maxLogEntries ≤ j → j - maxLogEntries ≤ e.term.toNat)

private theorem blessed_length_lt {blessed : List LogEntry → Prop}
    (hlen : ∀ L j e, blessed L → L[j]? = some e → maxLogEntries ≤ j → j - maxLogEntries ≤ e.term.toNat)
    {L : List LogEntry} (hL : blessed L) : L.length ≤ maxLogEntries + 2 ^ 32 := by
  by_cases h : L.length ≤ maxLogEntries
  · exact Nat.le_trans h (Nat.le_add_right _ _)
  · have hlt : L.length - 1 < L.length := by
      cases L with
      | nil => exact absurd (Nat.zero_le _) h
      | cons _ _ => exact Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one
    have hge : maxLogEntries ≤ L.length - 1 := by
      have hgt : maxLogEntries < L.length := Nat.lt_of_not_ge h
      exact Nat.le_sub_one_of_lt hgt
    have hlast : L[L.length - 1]? = some (L[L.length - 1]'hlt) := List.getElem?_eq_getElem hlt
    have hle := hlen L (L.length - 1) (L[L.length - 1]'hlt) hL hlast hge
    have hlt32 : (L[L.length - 1]'hlt).term.toNat < 2 ^ 32 := (L[L.length - 1]'hlt).term.toFin.isLt
    generalize maxLogEntries = M at hge hle ⊢
    omega

private theorem logInv_initial {n : UInt8} {c : Cluster} (h : Initial c) : LogInv n c := by
  refine ⟨fun L => L = [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L₁ L₂ h1 h2 k e₁ _ he1; subst h1; cases k <;> simp [logEntryAt] at he1
  · intro L m h1; subst h1; simp
  · intro L k e _ h1 he; subst h1; cases k <;> simp [logEntryAt] at he
  · intro i; rw [h.1 i, h.2.1 i]; exact ⟨rfl, rfl, fun e he => by cases he⟩
  · intro _ _ _ _ _ _ _ _ hs; exact False.elim (h.2.2.1 _ hs)
  · intro t i he; exact False.elim (h.2.2.2 t i he)
  · intro L k e h1 he; subst h1; cases k <;> simp [logEntryAt] at he
  · intro L j e h1 he; subst h1; simp at he

/-- Helper: extending `blessed` with a single newly-appended entry `L_new = L₀ ++ [e]`
    when `blessed L₀` and no entry of term `e.term` exists at index `L₀.length + 1` in any blessed log. -/
private theorem extend_blessed_pairwise
    {blessed : List LogEntry → Prop}
    (hmatch : ∀ L₁ L₂, blessed L₁ → blessed L₂ →
      ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
        e₁.term = e₂.term → L₁.take k = L₂.take k)
    (hpref : ∀ L m, blessed L → blessed (L.take m))
    {L₀ : List LogEntry} {e : LogEntry}
    (hL₀ : blessed L₀)
    (hfresh : ∀ L e₂, blessed L → logEntryAt L (L₀.length + 1) = some e₂ → e₂.term ≠ e.term) :
    let blessed' : List LogEntry → Prop := fun L => blessed L ∨ L = L₀ ++ [e]
    (∀ L₁ L₂, blessed' L₁ → blessed' L₂ →
      ∀ k e₁ e₂, logEntryAt L₁ k = some e₁ → logEntryAt L₂ k = some e₂ →
        e₁.term = e₂.term → L₁.take k = L₂.take k)
      ∧ (∀ L m, blessed' L → blessed' (L.take m)) := by
  refine ⟨?_, ?_⟩
  · intro L₁ L₂ h1 h2 k e₁ e₂ he1 he2 hteq
    rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
    · exact hmatch L₁ L₂ h1 h2 k e₁ e₂ he1 he2 hteq
    · have hklen := (logEntryAt_some_le_length he2).2
      simp only [List.length_append, List.length_singleton] at hklen
      by_cases hle : k ≤ L₀.length
      · rw [logEntryAt_append_singleton_lt hle] at he2
        rw [List.take_append_of_le_length hle]
        exact hmatch L₁ L₀ h1 hL₀ k e₁ e₂ he1 he2 hteq
      · have hkeq : k = L₀.length + 1 := by omega
        subst hkeq
        rw [logEntryAt_append_singleton_eq] at he2
        have : e₂ = e := Option.some.inj he2.symm
        subst this
        exact absurd hteq (hfresh L₁ e₁ h1 he1)
    · have hklen := (logEntryAt_some_le_length he1).2
      simp only [List.length_append, List.length_singleton] at hklen
      by_cases hle : k ≤ L₀.length
      · rw [logEntryAt_append_singleton_lt hle] at he1
        rw [List.take_append_of_le_length hle]
        exact hmatch L₀ L₂ hL₀ h2 k e₁ e₂ he1 he2 hteq
      · have hkeq : k = L₀.length + 1 := by omega
        subst hkeq
        rw [logEntryAt_append_singleton_eq] at he1
        have : e₁ = e := Option.some.inj he1.symm
        subst this
        exact absurd hteq.symm (hfresh L₂ e₂ h2 he2)
    · rfl
  · intro L m hL
    rcases hL with hL | rfl
    · exact Or.inl (hpref L m hL)
    · by_cases hm : m ≤ L₀.length
      · rw [List.take_append_of_le_length hm]
        exact Or.inl (hpref L₀ m hL₀)
      · rw [List.take_of_length_le (by simp; omega)]
        exact Or.inr rfl

private theorem logInv_step {n : UInt8} (hn : n.toNat ≤ 8) {c c' : Cluster}
    (hr : Reachable n .none c) (hinv : LogInv n c) (hstep : Step n .none c c') :
    LogInv n c' := by
  have hm := reachable_stateMatchesStable hr
  have hmono := (stateMatchesStable_step hm hstep).2
  have hr' : Reachable n .none c' := by
    obtain ⟨c₀, hi, hsteps⟩ := hr
    exact ⟨c₀, hi, ReflTransGen.tail hsteps hstep⟩
  obtain ⟨blessed, hmatch, hpref, hleadPref, hnodes, hsent, hnoReCand, htermOrig, hlenBd⟩ := hinv
  -- Common helper for Clause (6): `elected` never allows re-candidacy in the same term
  have hclause6 : ∀ (i : NodeId) (now : UInt64) (rand : Nat → Nat) (inp : Input),
      (∀ recs, inp ≠ .boot recs) →
      (∀ t j, c'.elected t j →
        (c.elected t j ∨ (j = i ∧ (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.role = .leader
          ∧ (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.term = t))) →
      (∀ j, j ≠ i → c'.nodes j = c.nodes j) →
      (c'.nodes i = (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state
        ∨ (c'.nodes i).role = .follower) →
      (c'.stable i).term = (handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp).state.term →
      ∀ t j, c'.elected t j →
        t ≤ (c'.stable j).term ∧ ¬((c'.nodes j).role = .candidate ∧ (c'.nodes j).term = t) := by
    intro i now rand inp hnb helec_or hotherN hnodeI hstabTermI t j hej
    rcases helec_or t j hej with hold | ⟨rfl, hleadOut, htermOut⟩
    · obtain ⟨htle, hnc⟩ := hnoReCand t j hold
      refine ⟨UInt32.le_trans htle (hmono j), ?_⟩
      rintro ⟨hcj, htj⟩
      by_cases hji : j = i
      · subst hji
        rcases hnodeI with hni | hfol
        · rw [hni] at hcj htj
          have horig := handleOut_candidate_votes { id := j, nodes := n, bug := .none }
            (c.nodes j) now rand inp hnb hcj
          rcases horig with ⟨_, hvf⟩ | ⟨_, _, hcandS, htermS, _⟩ | ⟨hcandS, htermS, _⟩
          · -- Started a new election: `out.state.term = (c.nodes j).term + 1 > (c.nodes j).term ≥ t`!
            -- Prove `out.state.term > (c.nodes j).term` via `handleOut`
            have hstrict : (c.nodes j).term < (handleOut { id := j, nodes := n, bug := .none } (c.nodes j) now rand inp).state.term := by
              have hcore := handleOut_hardState_and_term { id := j, nodes := n, bug := .none }
                (c.nodes j) (c.stable j) now rand inp hnb (hm j)
              -- If `out.state.role = .candidate` and `out.state.votedFor = some j` and `out.state.votes = setBit8 0 j`
              -- Actually: check directly whether `(c.nodes j).role = .candidate` or term strictly increased!
              -- Simpler: if `(c.nodes j).term = t`, we only need `t < out.state.term` when `timerElection` fired!
              -- Wait: `handleOut_candidate_votes` case 1 ONLY happens in `timerElection` where `s.term ≠ 0xFFFFFFFF` and `out.state.term = s.term + 1`!
              unfold handleOut at hcj htj ⊢
              cases inp with
              | boot recs => exact absurd rfl (hnb recs)
              | timer tid =>
                  dsimp only at hcj htj ⊢
                  by_cases hte : (tid == timerElection) = true
                  · simp only [hte, ↓reduceIte] at hcj htj ⊢
                    by_cases hskip : ((c.nodes j).role == .leader || (c.nodes j).term == 0xFFFFFFFF) = true
                    · simp only [hskip, ↓reduceIte] at hcj htj
                      exact False.elim (hnc ⟨hcj, htj⟩)
                    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcj htj ⊢
                      have hne : (c.nodes j).term ≠ 0xFFFFFFFF := fun h => by simp [h] at hskip
                      have hlt32 : (c.nodes j).term.toNat < 2 ^ 32 := (c.nodes j).term.toFin.isLt
                      have hneNat : (c.nodes j).term.toNat ≠ 0xFFFFFFFF := fun h => hne (UInt32.toNat_inj.mp h)
                      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
                      have h1 : (1 : UInt32).toNat = 1 := rfl
                      rw [h1, Nat.mod_eq_of_lt (by show (c.nodes j).term.toNat + 1 < 2 ^ 32; omega)]
                      omega
                  · simp only [hte, Bool.false_eq_true, ↓reduceIte] at hcj htj
                    by_cases hhb : (tid == timerHeartbeat) = true
                    · simp only [hhb, ↓reduceIte] at hcj htj
                      split at hcj <;> (try simp only [*, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, by assumption⟩))
                    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hcj htj
                      exact False.elim (hnc ⟨hcj, htj⟩)
              | request _ _ =>
                  dsimp only at hcj htj
                  by_cases hnl : ((c.nodes j).role != .leader) = true
                  · simp only [hnl, ↓reduceIte] at hcj htj; exact False.elim (hnc ⟨hcj, htj⟩)
                  · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hcj
                    have hle : (c.nodes j).role = .leader := by
                      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnl; exact hnl
                    split at hcj
                    · split at hcj <;> simp [hle] at hcj
                    · split at hcj <;> simp [hle] at hcj
              | msg fromNode m =>
                  cases m with
                  | requestVote term _ _ =>
                      dsimp only at hcj htj
                      cases hlc : (c.nodes j).lastLeaderContact <;> simp only [hlc] at hcj htj <;>
                      · split at hcj
                        · rename_i hw; simp only [hw, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, htj⟩)
                        · rename_i hnw; simp only [hnw, Bool.false_eq_true, ↓reduceIte] at htj
                          split at hcj
                          · rename_i hlt; simp only [hlt, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, htj⟩)
                          · rename_i hnlt; simp only [hnlt, ↓reduceIte] at htj
                            by_cases hgt : term > (c.nodes j).term
                            · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcj
                              split at hcj <;> cases hcj
                            · simp only [hgt, ↓reduceIte] at hcj htj
                              split at hcj
                              · rename_i hcv; simp only [hcv, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, htj⟩)
                              · rename_i hncv; simp only [hncv, Bool.false_eq_true, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, htj⟩)
                  | voteReply term granted =>
                      dsimp only at hcj htj
                      by_cases hgt : term > (c.nodes j).term
                      · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcj; cases hcj
                      · simp only [hgt, ↓reduceIte] at hcj htj
                        by_cases hign : ((c.nodes j).role != .candidate || term != (c.nodes j).term || !granted) = true
                        · simp only [hign, ↓reduceIte] at hcj htj; exact False.elim (hnc ⟨hcj, htj⟩)
                        · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcj htj
                          split at hcj
                          · cases hcj
                          · rename_i hnm; simp only [hnm, ↓reduceIte] at htj; exact False.elim (hnc ⟨hcj, htj⟩)
                  | appendEntries term _ _ _ _ _ =>
                      dsimp only at hcj htj
                      by_cases hlt : term < (c.nodes j).term
                      · simp only [hlt, ↓reduceIte] at hcj htj; exact False.elim (hnc ⟨hcj, htj⟩)
                      · simp only [hlt, ↓reduceIte] at hcj
                        by_cases hgt : term > (c.nodes j).term
                        · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcj
                          split at hcj
                          · cases hcj
                          · dsimp only at hcj; rw [(applyCommitted_role_votes _ false).1] at hcj; cases hcj
                        · simp only [hgt, ↓reduceIte] at hcj
                          split at hcj
                          · cases hcj
                          · dsimp only at hcj; rw [(applyCommitted_role_votes _ false).1] at hcj; cases hcj
                  | appendReply term _ _ _ =>
                      dsimp only at hcj htj
                      by_cases hgt : term > (c.nodes j).term
                      · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hcj; cases hcj
                      · simp only [hgt, ↓reduceIte] at hcj htj
                        by_cases hign : ((c.nodes j).role != .leader || term != (c.nodes j).term) = true
                        · simp only [hign, ↓reduceIte] at hcj htj; exact False.elim (hnc ⟨hcj, htj⟩)
                        · simp only [hign, Bool.false_eq_true, ↓reduceIte] at hcj
                          have hle : (c.nodes j).role = .leader := by
                            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hign
                            exact hign.1
                          split at hcj
                          · dsimp only at hcj; rw [(applyCommitted_role_votes _ true).1] at hcj; simp [hle] at hcj
                          · simp [hle] at hcj
            rw [htj] at hstrict
            have hle1 : t.toNat ≤ (c.nodes j).term.toNat := by
              rw [← (hm j).1]; exact UInt32.le_iff_toNat_le.mp htle
            have hlt2 : (c.nodes j).term.toNat < t.toNat := UInt32.lt_iff_toNat_lt.mp hstrict
            omega
          · exact hnc ⟨hcandS, htermS.symm.trans htj⟩
          · exact hnc ⟨hcandS, htermS.symm.trans htj⟩
        · rw [hfol] at hcj; cases hcj
      · rw [hotherN j hji] at hcj htj
        exact hnc ⟨hcj, htj⟩
    · refine ⟨by rw [hstabTermI, htermOut]; exact UInt32.le_refl _, ?_⟩
      rintro ⟨hcj, _⟩
      rcases hnodeI with hni | hfol
      · rw [hni, hleadOut] at hcj; cases hcj
      · rw [hfol] at hcj; cases hcj
  cases hstep with
  | crash i hi =>
      refine ⟨blessed, hmatch, hpref, ?_, ?_, hsent, ?_, htermOrig, hlenBd⟩
      · intro L k e lid hL he hlr hlt
        by_cases hli : lid = i
        · subst hli; simp [updateFn_self, bootState] at hlr
        · simp only [updateFn_other _ _ hli] at hlr hlt ⊢
          exact hleadPref L k e lid hL he hlr hlt
      · intro j
        by_cases hji : j = i
        · subst hji
          simp only [updateFn_self, bootState]
          obtain ⟨hbl, hst, htm⟩ := hnodes j
          rw [hst, (hm j).1]
          exact ⟨hbl, trivial, htm⟩
        · simp only [updateFn_other _ _ hji]
          exact hnodes j
      · intro t j hej
        obtain ⟨htle, hnc⟩ := hnoReCand t j hej
        refine ⟨htle, ?_⟩
        by_cases hji : j = i
        · subst hji; rintro ⟨hc, _⟩; simp [updateFn_self, bootState] at hc
        · simp only [updateFn_other _ _ hji]; exact hnc
  | torn i now rand inp k hi hvalid hk =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      -- Show `(stepTornCluster ...).stable i` has a blessed log with all entry terms ≤ stable'.term
      have htornLog : blessed ((stepTornCluster n .none c i now rand inp k).stable i).log
          ∧ ∀ e ∈ ((stepTornCluster n .none c i now rand inp k).stable i).log,
              e.term ≤ ((stepTornCluster n .none c i now rand inp k).stable i).term := by
        simp only [stepTornCluster, updateFn_self]
        have htermlo : (c.nodes i).term ≤ (applyWalRecords (c.stable i) (out.walOps.take k)).term := by
          rw [← (hm i).1]; exact hcore.2.2.2 k
        rcases handleOut_log_effect { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb with
          ⟨_, hhsOnly⟩ | ⟨e, _, _, _, _, hwalEq, _⟩ | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, htermOut, hprev, _, hwalOr⟩
        · have hlogEq : (applyWalRecords (c.stable i) (out.walOps.take k)).log = (c.stable i).log :=
            applyWalRecords_hardState_only (c.stable i) (out.walOps.take k)
              (fun r hr => hhsOnly r (List.mem_of_mem_take hr))
          rw [hlogEq, (hnodes i).2.1]
          exact ⟨(hnodes i).1, fun e he => UInt32.le_trans ((hnodes i).2.2 e he) htermlo⟩
        · -- `out.walOps.length = 1` and `k < 1` forces `k = 0`!
          have hk0 : k = 0 := by
            have hk' : k < out.walOps.length := hk
            have : out.walOps.length = 1 := by rw [hwalEq]; rfl
            omega
          subst hk0
          simp only [List.take_zero, applyWalRecords, List.foldl_nil]
          rw [(hnodes i).2.1, (hm i).1]
          exact ⟨(hnodes i).1, (hnodes i).2.2⟩
        · -- `appendEntries`: `out.walOps` is `walLog` or `hardState t none :: walLog`
          rw [hinp] at hvalid
          rcases hsent fromNode i t prevIdx prevTerm lc sa entries hvalid with
            rfl | ⟨L_src, hblSrc, htmSrc, hprevSrc, hincSrc⟩
          · -- `entries = []`: `mergeEntries` emits `walLog = []`
            have hwalLogNil : (mergeEntries (c.nodes i).log prevIdx []).2.1 = [] := rfl
            rcases hwalOr with hwalEq | hwalEq
            · rw [hwalEq, hwalLogNil] at hk; simp at hk
            · rw [hwalEq, hwalLogNil] at hk
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0
              simp only [List.take_zero, applyWalRecords, List.foldl_nil]
              rw [(hnodes i).2.1, (hm i).1]
              exact ⟨(hnodes i).1, (hnodes i).2.2⟩
          · -- Non-empty `entries` from blessed `L_src`
            have hlenSrc : L_src.length ≤ maxLogEntries + 2 ^ 32 := blessed_length_lt hlenBd hblSrc
            have hlenEnt : prevIdx.toNat + entries.length ≤ L_src.length := by
              cases hne : entries.length with
              | zero =>
                  -- `entries = []`? Actually `entries` could be `[]` if `hsent` gave `Or.inr`!
                  -- Let's handle `entries = []` directly: if `prevIdx = 0` then `0 ≤ L_src.length`; else `prevIdx.toNat ≤ L_src.length`!
                  rcases hprevSrc with rfl | hps
                  · simp
                  · rw [logAt_eq_logEntryAt] at hps
                    cases h2 : logEntryAt L_src prevIdx.toNat with
                    | none => rw [h2] at hps; cases hps
                    | some e2 => have := (logEntryAt_some_le_length h2).2; omega
              | succ m =>
                  have hltm : m < entries.length := by omega
                  have hlast : entries[m]? = some (entries[m]'hltm) := List.getElem?_eq_getElem hltm
                  have hsrcLast := hincSrc m (entries[m]'hltm) hlast
                  have := getElem?_some_lt hsrcLast
                  omega
            have hbd64 : prevIdx.toNat + entries.length + 1 < UInt64.size := by
              change prevIdx.toNat + entries.length + 1 < 2 ^ 64
              unfold maxLogEntries at hlenSrc
              omega
            have hprevMatch : (c.nodes i).log.take prevIdx.toNat = L_src.take prevIdx.toNat
                ∧ prevIdx.toNat ≤ L_src.length := by
              rcases hprev with rfl | hpl
              · exact ⟨by simp, Nat.zero_le _⟩
              · rcases hprevSrc with h0 | hps
                · rw [h0] at hpl; simp [logAt] at hpl
                · rw [logAt_eq_logEntryAt] at hpl hps
                  cases h1 : logEntryAt (c.nodes i).log prevIdx.toNat with
                  | none => rw [h1] at hpl; cases hpl
                  | some e1 =>
                      cases h2 : logEntryAt L_src prevIdx.toNat with
                      | none => rw [h2] at hps; cases hps
                      | some e2 =>
                          rw [h1] at hpl; rw [h2] at hps
                          have hteq : e1.term = e2.term :=
                            (Option.some.inj hpl).trans (Option.some.inj hps).symm
                          exact ⟨hmatch _ _ (hnodes i).1 hblSrc prevIdx.toNat e1 e2 h1 h2 hteq,
                            (logEntryAt_some_le_length h2).2⟩
            have hms := mergeEntries_spec blessed hmatch (c.nodes i).log L_src (hnodes i).1 hblSrc
              prevIdx entries hbd64 hprevMatch hincSrc
            -- Whether `out.walOps = walLog` or `hardState t none :: walLog`, applying `take k` yields a prefix of `log` or `res.1`
            have hresBl : blessed (mergeEntries (c.nodes i).log prevIdx entries).1 := by
              rcases hms.1 with h1 | h2
              · rw [h1]; exact (hnodes i).1
              · rw [h2]; exact hpref L_src _ hblSrc
            have hresTerm : ∀ e ∈ (mergeEntries (c.nodes i).log prevIdx entries).1, e.term ≤ t := by
              intro e he
              rcases hms.1 with h1 | h2
              · rw [h1] at he; exact UInt32.le_trans ((hnodes i).2.2 e he) hge
              · rw [h2] at he; exact htmSrc e (List.mem_of_mem_take he)
            rcases hwalOr with hwalEq | hwalEq
            · rw [hwalEq]
              rw [hwalEq] at htermlo
              rcases hms.2.2 (c.stable i) k (hnodes i).2.1 with ⟨m, hmLog⟩ | ⟨m, hmRes⟩
              · rw [hmLog]
                refine ⟨hpref _ m (hnodes i).1, fun e he => ?_⟩
                exact UInt32.le_trans ((hnodes i).2.2 e (List.mem_of_mem_take he)) htermlo
              · rw [hmRes]
                -- Note: in `hwalEq` (no hardState), `out.state.term = (c.nodes i).term = t`!
                have hteq' : t ≤ (applyWalRecords (c.stable i) ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take k)).term := by
                  have hnohs := mergeEntries_no_hardState (c.nodes i).log prevIdx entries
                  have htk := applyWalRecords_no_hardState (c.stable i)
                    ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take k)
                    (fun r hr => hnohs r (List.mem_of_mem_take hr))
                  rw [htk.1, (hm i).1]
                  have hst_eq : (c.nodes i).term = t := by
                    have htkFull := applyWalRecords_no_hardState (c.stable i) out.walOps (by
                      rw [hwalEq]; exact hnohs)
                    rw [← (hm i).1, ← htkFull.1, hcore.2.1, htermOut]
                  rw [hst_eq]; exact UInt32.le_refl _
                refine ⟨hpref _ m hresBl, fun e he => ?_⟩
                exact UInt32.le_trans (hresTerm e (List.mem_of_mem_take he)) hteq'
            · rw [hwalEq]
              cases k with
              | zero =>
                  simp only [List.take_zero, applyWalRecords, List.foldl_nil]
                  rw [(hnodes i).2.1, (hm i).1]
                  exact ⟨(hnodes i).1, (hnodes i).2.2⟩
              | succ k' =>
                  simp only [List.take_succ_cons, applyWalRecords, List.foldl_cons, applyWalRecord]
                  have htermEq : (applyWalRecords { (c.stable i) with term := t, votedFor := none }
                      ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take k')).term = t := by
                    have hnohs := mergeEntries_no_hardState (c.nodes i).log prevIdx entries
                    exact (applyWalRecords_no_hardState { (c.stable i) with term := t, votedFor := none }
                      ((mergeEntries (c.nodes i).log prevIdx entries).2.1.take k')
                      (fun r hr => hnohs r (List.mem_of_mem_take hr))).1
                  rcases hms.2.2 { (c.stable i) with term := t, votedFor := none } k' (hnodes i).2.1 with
                    ⟨m, hmLog⟩ | ⟨m, hmRes⟩
                  · unfold applyWalRecords at hmLog htermEq
                    rw [hmLog, htermEq]
                    exact ⟨hpref _ m (hnodes i).1, fun e he =>
                      UInt32.le_trans ((hnodes i).2.2 e (List.mem_of_mem_take he)) hge⟩
                  · unfold applyWalRecords at hmRes htermEq
                    rw [hmRes, htermEq]
                    exact ⟨hpref _ m hresBl, fun e he => hresTerm e (List.mem_of_mem_take he)⟩
      refine ⟨blessed, hmatch, hpref, ?_, ?_, hsent, ?_, htermOrig, hlenBd⟩
      · intro L k' e lid hL he hlr hlt
        by_cases hli : lid = i
        · subst hli; simp [stepTornCluster, updateFn_self, bootState] at hlr
        · simp only [stepTornCluster, updateFn_other _ _ hli] at hlr hlt ⊢
          exact hleadPref L k' e lid hL he hlr hlt
      · intro j
        by_cases hji : j = i
        · subst hji
          simp only [stepTornCluster, updateFn_self, bootState] at htornLog ⊢
          exact ⟨htornLog.1, trivial, htornLog.2⟩
        · simp only [stepTornCluster, updateFn_other _ _ hji]
          exact hnodes j
      · intro t j hej
        obtain ⟨htle, hnc⟩ := hnoReCand t j hej
        refine ⟨UInt32.le_trans htle (hmono j), ?_⟩
        by_cases hji : j = i
        · subst hji; rintro ⟨hc, _⟩; simp [stepTornCluster, updateFn_self, bootState] at hc
        · simp only [stepTornCluster, updateFn_other _ _ hji]; exact hnc
  | input i now rand inp hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
      have hstab_i : (stepInputCluster n .none c i now rand inp).stable i =
          applyWalRecords (c.stable i) out.walOps := by
        simp [stepInputCluster, updateFn_self, hns, out]
      have hclause6' := hclause6 i now rand inp hnb
        (fun t j hej => hej)
        (fun j hji => by simp [stepInputCluster, updateFn_other _ _ hji])
        (Or.inl (by simp [stepInputCluster, updateFn_self]))
        (by rw [hstab_i]; exact hcore.2.1)
      rcases handleOut_log_effect { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb with
        ⟨hlogEq, hhsOnly⟩ | ⟨eNew, heTerm, hlogEq, hleadOut, htermOut, hwalEq, hcaseApp⟩ | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, htermOut, hprev, hlogEq, hwalOr⟩
      · -- Case 1: log unchanged, walOps has only HardState
        have hstabLog : ((stepInputCluster n .none c i now rand inp).stable i).log = out.state.log := by
          rw [hstab_i, applyWalRecords_hardState_only _ _ hhsOnly, (hnodes i).2.1, hlogEq]
        refine ⟨blessed, hmatch, hpref, ?_, ?_, ?_, hclause6', ?_, hlenBd⟩
        · intro L k e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli
            simp only [stepInputCluster, updateFn_self] at hlr hlt ⊢
            have horig := handleOut_leader_origin { id := lid, nodes := n, bug := .none }
              (c.nodes lid) now rand inp hnb hlr
            rcases horig with ⟨hleS, htermS⟩ | ⟨_, _, hcandS, htermS, _⟩
            · rw [hlogEq]
              exact hleadPref L k e lid hL he hleS (htermS.symm.trans hlt)
            · -- Impossible: `voteReply` leader election appends `noopEntry`, contradicting `hlogEq`
              -- Actually even simpler: `c'.elected e.term lid` and `c.elected e.term lid'` implies `lid' = lid`,
              -- contradicting `hnoReCand`!
              obtain ⟨lid', hlid'⟩ := htermOrig L k e hL he
              have heqLid : lid' = lid :=
                election_safety_history hn hr' e.term lid' lid (Or.inl hlid')
                  (Or.inr ⟨rfl, hlr, hlt⟩)
              subst heqLid
              exact False.elim ((hnoReCand e.term lid' hlid').2 ⟨hcandS, htermS.symm.trans hlt⟩)
          · simp only [stepInputCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            exact hleadPref L k e lid hL he hlr hlt
        · intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepInputCluster, updateFn_self]
            refine ⟨by rw [hlogEq]; exact (hnodes j).1, ?_, fun e he => ?_⟩
            · simpa [stepInputCluster, updateFn_self] using hstabLog
            · rw [hlogEq] at he; exact UInt32.le_trans ((hnodes j).2.2 e he) hcore.1
          · simp only [stepInputCluster, updateFn_other _ _ hji]; exact hnodes j
        · intro src dst t' prevIdx prevTerm lc sa entries hmem
          simp only [stepInputCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · exact hsent src dst t' prevIdx prevTerm lc sa entries hold
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx prevTerm lc sa entries hnew
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · right
              refine ⟨out.state.log, by rw [hlogEq]; exact (hnodes src).1, ?_, hp, hinc⟩
              intro e he
              dsimp only [out] at he
              rw [htOut]
              rw [hlogEq] at he
              exact UInt32.le_trans ((hnodes src).2.2 e he) hcore.1
        · intro L k e hL he
          obtain ⟨lid, hlid⟩ := htermOrig L k e hL he
          exact ⟨lid, Or.inl hlid⟩
      · -- Case 2: leader appends `eNew` with `eNew.term = (c.nodes i).term`
        have hfresh : ∀ L e₂, blessed L → logEntryAt L ((c.nodes i).log.length + 1) = some e₂ → e₂.term ≠ eNew.term := by
          intro L e₂ hL he2 hteq
          rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hleS, _⟩
          · obtain ⟨lid', hlid'⟩ := htermOrig L _ e₂ hL he2
            have heqLid : lid' = i :=
              election_safety_history hn hr' e₂.term lid' i (Or.inl hlid')
                (Or.inr ⟨rfl, hleadOut, htermOut.trans (heTerm.symm.trans hteq.symm)⟩)
            subst heqLid
            exact (hnoReCand e₂.term lid' hlid').2 ⟨hcandS, heTerm.symm.trans hteq.symm⟩
          · have hle := (hleadPref L ((c.nodes i).log.length + 1) e₂ i hL he2 hleS
              (heTerm.symm.trans hteq.symm)).1
            omega
        have hext := extend_blessed_pairwise hmatch hpref (hnodes i).1 hfresh
        let blessed' : List LogEntry → Prop := fun L => blessed L ∨ L = (c.nodes i).log ++ [eNew]
        have hstabLog : ((stepInputCluster n .none c i now rand inp).stable i).log = out.state.log := by
          rw [hstab_i, hwalEq]
          simp only [applyWalRecords, List.foldl_cons, List.foldl_nil, applyWalRecord]
          rw [(hnodes i).2.1, hlogEq]
        refine ⟨blessed', hext.1, hext.2, ?_, ?_, ?_, hclause6', ?_, ?_⟩
        · -- (3) leader prefix
          intro L k e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli
            simp only [stepInputCluster, updateFn_self] at hlr hlt ⊢
            rw [hlogEq]
            rcases hL with hL | rfl
            · rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hleS, _⟩
              · -- `i` was just elected in `htermOut`: no entry in old `blessed` can have term `(c.nodes lid).term`!
                obtain ⟨lid', hlid'⟩ := htermOrig L k e hL he
                have heqLid : lid' = lid :=
                  election_safety_history hn hr' e.term lid' lid (Or.inl hlid')
                    (Or.inr ⟨rfl, hleadOut, hlt⟩)
                subst heqLid
                exact False.elim ((hnoReCand e.term lid' hlid').2 ⟨hcandS, htermOut.symm.trans hlt⟩)
              · obtain ⟨hkle, hteq⟩ := hleadPref L k e lid hL he hleS (htermOut.symm.trans hlt)
                refine ⟨by simp; omega, ?_⟩
                rw [List.take_append_of_le_length hkle]
                exact hteq
            · exact ⟨(logEntryAt_some_le_length he).2, rfl⟩
          · simp only [stepInputCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            rcases hL with hL | rfl
            · exact hleadPref L k e lid hL he hlr hlt
            · have hklen := (logEntryAt_some_le_length he).2
              simp only [List.length_append, List.length_singleton] at hklen
              by_cases hle : k ≤ (c.nodes i).log.length
              · rw [logEntryAt_append_singleton_lt hle] at he
                rw [List.take_append_of_le_length hle]
                exact hleadPref _ k e lid (hnodes i).1 he hlr hlt
              · have hkeq : k = (c.nodes i).log.length + 1 := by omega
                subst hkeq
                rw [logEntryAt_append_singleton_eq] at he
                have : e = eNew := Option.some.inj he.symm
                subst this
                have heqLid : lid = i :=
                  election_safety_history hn hr' e.term lid i
                    (Or.inl (by
                      have hrec := reachable_electionInv hn hr
                      obtain ⟨_, _, _, _, _, _, hld, _⟩ := hrec
                      rw [← hlt]; exact hld lid hlr))
                    (Or.inr ⟨rfl, hleadOut, htermOut.trans heTerm.symm⟩)
                exact absurd heqLid hli
        · -- (4) node & stable logs
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepInputCluster, updateFn_self]
            refine ⟨Or.inr hlogEq, ?_, fun e he => ?_⟩
            · simpa [stepInputCluster, updateFn_self] using hstabLog
            · rw [hlogEq, List.mem_append, List.mem_singleton] at he
              rw [htermOut]
              rcases he with hold | rfl
              · exact (hnodes j).2.2 e hold
              · rw [heTerm]; exact UInt32.le_refl _
          · simp only [stepInputCluster, updateFn_other _ _ hji]
            exact ⟨Or.inl (hnodes j).1, (hnodes j).2.1, (hnodes j).2.2⟩
        · -- (5) sent AppendEntries
          intro src dst t' prevIdx prevTerm lc sa entries hmem
          simp only [stepInputCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · rcases hsent src dst t' prevIdx prevTerm lc sa entries hold with
              rfl | ⟨L, hL, htm, hp, hinc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨L, Or.inl hL, htm, hp, hinc⟩
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx prevTerm lc sa entries hnew
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · right
              refine ⟨out.state.log, Or.inr hlogEq, ?_, hp, hinc⟩
              intro e he
              rw [htOut, htermOut]
              rw [hlogEq, List.mem_append, List.mem_singleton] at he
              rcases he with hold | rfl
              · exact (hnodes src).2.2 e hold
              · rw [heTerm]; exact UInt32.le_refl _
        · -- (7) entry term origin
          intro L k e hL he
          rcases hL with hL | rfl
          · obtain ⟨lid, hlid⟩ := htermOrig L k e hL he
            exact ⟨lid, Or.inl hlid⟩
          · have hklen := (logEntryAt_some_le_length he).2
            simp only [List.length_append, List.length_singleton] at hklen
            by_cases hle : k ≤ (c.nodes i).log.length
            · rw [logEntryAt_append_singleton_lt hle] at he
              obtain ⟨lid, hlid⟩ := htermOrig _ k e (hnodes i).1 he
              exact ⟨lid, Or.inl hlid⟩
            · have hkeq : k = (c.nodes i).log.length + 1 := by omega
              subst hkeq
              rw [logEntryAt_append_singleton_eq] at he
              have : e = eNew := Option.some.inj he.symm
              subst this
              exact ⟨i, Or.inr ⟨rfl, hleadOut, htermOut.trans heTerm.symm⟩⟩
        · -- (8) log length bound
          intro L j e hL he hj
          rcases hL with hL | rfl
          · exact hlenBd L j e hL he hj
          · by_cases hjlt : j < (c.nodes i).log.length
            · rw [List.getElem?_append_left hjlt] at he
              exact hlenBd _ j e (hnodes i).1 he hj
            · have hjeq : j = (c.nodes i).log.length := by
                have : j < ((c.nodes i).log ++ [eNew]).length := getElem?_some_lt he
                simp at this; omega
              subst hjeq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at he
              subst he
              rcases hcaseApp with ⟨hcandS, _⟩ | ⟨_, hltCap⟩
              · by_cases hcapEq : (c.nodes i).log.length = maxLogEntries
                · rw [hcapEq, Nat.sub_self]; exact Nat.zero_le _
                · have hgtCap : maxLogEntries < (c.nodes i).log.length :=
                    Nat.lt_of_le_of_ne hj (Ne.symm hcapEq)
                  have hprevIdx : maxLogEntries ≤ (c.nodes i).log.length - 1 :=
                    Nat.le_sub_one_of_lt hgtCap
                  have hprevLt : (c.nodes i).log.length - 1 < (c.nodes i).log.length :=
                    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap) Nat.zero_lt_one
                  have hprevGet : (c.nodes i).log[(c.nodes i).log.length - 1]? =
                      some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) :=
                    List.getElem?_eq_getElem hprevLt
                  have hprevBd := hlenBd _ _ _ (hnodes i).1 hprevGet hprevIdx
                  have hprevLe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≤ (c.nodes i).term :=
                    (hnodes i).2.2 _ (List.getElem_mem hprevLt)
                  have hprevNe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≠ (c.nodes i).term := by
                    intro heqT
                    have hentry : logEntryAt (c.nodes i).log (c.nodes i).log.length =
                        some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) := by
                      have hpos : 0 < (c.nodes i).log.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap
                      have heq : (c.nodes i).log.length = ((c.nodes i).log.length - 1) + 1 :=
                        (Nat.sub_add_cancel hpos).symm
                      conv => lhs; rw [heq]
                      exact hprevGet
                    obtain ⟨lid', hlid'⟩ := htermOrig _ _ _ (hnodes i).1 hentry
                    rw [heqT] at hlid'
                    have heqLid : lid' = i :=
                      election_safety_history hn hr' (c.nodes i).term lid' i (Or.inl hlid')
                        (Or.inr ⟨rfl, hleadOut, htermOut⟩)
                    subst heqLid
                    exact (hnoReCand (c.nodes lid').term lid' hlid').2 ⟨hcandS, rfl⟩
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
      · -- Case 3: follower merges incoming `AppendEntries` -> `out.state.log` is ALREADY blessed!
        rw [hinp] at hvalid
        have hmergeRes : blessed out.state.log
            ∧ ((stepInputCluster n .none c i now rand inp).stable i).log = out.state.log
            ∧ (∀ e ∈ out.state.log, e.term ≤ out.state.term) := by
          rcases hsent fromNode i t prevIdx prevTerm lc sa entries hvalid with
            rfl | ⟨L_src, hblSrc, htmSrc, hprevSrc, hincSrc⟩
          · have hmNil : (mergeEntries (c.nodes i).log prevIdx []).1 = (c.nodes i).log := rfl
            have hwNil : (mergeEntries (c.nodes i).log prevIdx []).2.1 = [] := rfl
            rw [hlogEq, hmNil]
            refine ⟨(hnodes i).1, ?_, fun e he => ?_⟩
            · rw [hstab_i]
              rcases hwalOr with hwe | hwe
              · rw [hwe, hwNil]; exact (hnodes i).2.1
              · rw [hwe, hwNil]; simp [applyWalRecords, applyWalRecord, (hnodes i).2.1]
            · rw [htermOut]; exact UInt32.le_trans ((hnodes i).2.2 e he) hge
          · have hlenSrc : L_src.length ≤ maxLogEntries + 2 ^ 32 := blessed_length_lt hlenBd hblSrc
            have hlenEnt : prevIdx.toNat + entries.length ≤ L_src.length := by
              cases hne : entries.length with
              | zero =>
                  -- `entries = []`? Actually `entries` could be `[]` if `hsent` gave `Or.inr`!
                  -- Let's handle `entries = []` directly: if `prevIdx = 0` then `0 ≤ L_src.length`; else `prevIdx.toNat ≤ L_src.length`!
                  rcases hprevSrc with rfl | hps
                  · simp
                  · rw [logAt_eq_logEntryAt] at hps
                    cases h2 : logEntryAt L_src prevIdx.toNat with
                    | none => rw [h2] at hps; cases hps
                    | some e2 => have := (logEntryAt_some_le_length h2).2; omega
              | succ m =>
                  have hltm : m < entries.length := by omega
                  have hlast : entries[m]? = some (entries[m]'hltm) := List.getElem?_eq_getElem hltm
                  have hsrcLast := hincSrc m (entries[m]'hltm) hlast
                  have := getElem?_some_lt hsrcLast
                  omega
            have hbd64 : prevIdx.toNat + entries.length + 1 < UInt64.size := by
              change prevIdx.toNat + entries.length + 1 < 2 ^ 64
              unfold maxLogEntries at hlenSrc
              omega
            have hprevMatch : (c.nodes i).log.take prevIdx.toNat = L_src.take prevIdx.toNat
                ∧ prevIdx.toNat ≤ L_src.length := by
              rcases hprev with rfl | hpl
              · exact ⟨by simp, Nat.zero_le _⟩
              · rcases hprevSrc with h0 | hps
                · rw [h0] at hpl; simp [logAt] at hpl
                · rw [logAt_eq_logEntryAt] at hpl hps
                  cases h1 : logEntryAt (c.nodes i).log prevIdx.toNat with
                  | none => rw [h1] at hpl; cases hpl
                  | some e1 =>
                      cases h2 : logEntryAt L_src prevIdx.toNat with
                      | none => rw [h2] at hps; cases hps
                      | some e2 =>
                          rw [h1] at hpl; rw [h2] at hps
                          have hteq : e1.term = e2.term :=
                            (Option.some.inj hpl).trans (Option.some.inj hps).symm
                          exact ⟨hmatch _ _ (hnodes i).1 hblSrc prevIdx.toNat e1 e2 h1 h2 hteq,
                            (logEntryAt_some_le_length h2).2⟩
            have hms := mergeEntries_spec blessed hmatch (c.nodes i).log L_src (hnodes i).1 hblSrc
              prevIdx entries hbd64 hprevMatch hincSrc
            refine ⟨?_, ?_, ?_⟩
            · rw [hlogEq]
              rcases hms.1 with h1 | h2
              · rw [h1]; exact (hnodes i).1
              · rw [h2]; exact hpref L_src _ hblSrc
            · rw [hstab_i, hlogEq]
              rcases hwalOr with hwe | hwe
              · rw [hwe]; exact hms.2.1 (c.stable i) (hnodes i).2.1
              · rw [hwe]
                simp only [applyWalRecords, List.foldl_cons, applyWalRecord]
                exact hms.2.1 { (c.stable i) with term := t, votedFor := none } (hnodes i).2.1
            · intro e he
              rw [hlogEq] at he
              rw [htermOut]
              rcases hms.1 with h1 | h2
              · rw [h1] at he; exact UInt32.le_trans ((hnodes i).2.2 e he) hge
              · rw [h2] at he; exact htmSrc e (List.mem_of_mem_take he)
        refine ⟨blessed, hmatch, hpref, ?_, ?_, ?_, hclause6', ?_, hlenBd⟩
        · intro L k e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli
            simp only [stepInputCluster, updateFn_self] at hlr
            -- `appendEntries` when accepted always yields `role = .follower`!
            have horig := handleOut_leader_origin { id := lid, nodes := n, bug := .none }
              (c.nodes lid) now rand inp hnb hlr
            rcases horig with ⟨hleS, htermS⟩ | ⟨_, hinpV, _, _, _⟩
            · -- Actually `appendEntries` with `prevOk` sets `role := .follower`, so `hlr` is impossible!
              -- Wait: `out.state.role = .follower`, let's contradict directly!
              rw [hinp] at hlr
              unfold handleOut at hlr
              dsimp only at hlr
              have hnotlt : ¬(t < (c.nodes lid).term) := by
                intro hlt'
                have h1 := UInt32.le_iff_toNat_le.mp hge
                have h2 := UInt32.lt_iff_toNat_lt.mp hlt'
                omega
              simp only [hnotlt, ↓reduceIte] at hlr
              by_cases hgt : t > (c.nodes lid).term
              · simp only [hgt, ↓reduceIte, Bloodline.Raft.stepDown] at hlr
                split at hlr
                · cases hlr
                · dsimp only at hlr; rw [(applyCommitted_role_votes _ false).1] at hlr; cases hlr
              · simp only [hgt, ↓reduceIte] at hlr
                split at hlr
                · cases hlr
                · dsimp only at hlr; rw [(applyCommitted_role_votes _ false).1] at hlr; cases hlr
            · rw [hinp] at hinpV; cases hinpV
          · simp only [stepInputCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            exact hleadPref L k e lid hL he hlr hlt
        · intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepInputCluster, updateFn_self]
            exact ⟨hmergeRes.1, by simpa [stepInputCluster, updateFn_self] using hmergeRes.2.1, hmergeRes.2.2⟩
          · simp only [stepInputCluster, updateFn_other _ _ hji]; exact hnodes j
        · intro src dst t' prevIdx' prevTerm' lc' sa' entries' hmem
          simp only [stepInputCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · exact hsent src dst t' prevIdx' prevTerm' lc' sa' entries' hold
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx' prevTerm' lc' sa' entries' hnew
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨out.state.log, hmergeRes.1, by rw [htOut]; exact hmergeRes.2.2, hp, hinc⟩
        · intro L k e hL he
          obtain ⟨lid, hlid⟩ := htermOrig L k e hL he
          exact ⟨lid, Or.inl hlid⟩
  | partialStep i now rand inp k hi hvalid =>
      have hnb : ∀ recs, inp ≠ .boot recs := by intro recs heq; rw [heq] at hvalid; exact hvalid
      have hns := handleOut_not_staged { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp rfl
      have hcore := handleOut_hardState_and_term { id := i, nodes := n, bug := .none }
        (c.nodes i) (c.stable i) now rand inp hnb (hm i)
      let out := handleOut { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp
      have hstab_i : (stepPartialCluster n .none c i now rand inp k).stable i =
          applyWalRecords (c.stable i) out.walOps := by
        simp [stepPartialCluster, updateFn_self, hns, out]
      have hclause6' := hclause6 i now rand inp hnb
        (fun t j hej => hej)
        (fun j hji => by simp [stepPartialCluster, updateFn_other _ _ hji])
        (Or.inr (by simp [stepPartialCluster, updateFn_self, bootState]))
        (by rw [hstab_i]; exact hcore.2.1)
      rcases handleOut_log_effect { id := i, nodes := n, bug := .none } (c.nodes i) now rand inp hnb with
        ⟨hlogEq, hhsOnly⟩ | ⟨eNew, heTerm, hlogEq, hleadOut, htermOut, hwalEq, hcaseApp⟩ | ⟨fromNode, t, prevIdx, prevTerm, lc, sa, entries, hinp, hge, htermOut, hprev, hlogEq, hwalOr⟩
      · -- Case 1: log unchanged
        have hstabLog : ((stepPartialCluster n .none c i now rand inp k).stable i).log = out.state.log := by
          rw [hstab_i, applyWalRecords_hardState_only _ _ hhsOnly, (hnodes i).2.1, hlogEq]
        refine ⟨blessed, hmatch, hpref, ?_, ?_, ?_, hclause6', ?_, hlenBd⟩
        · intro L k' e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
          · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            exact hleadPref L k' e lid hL he hlr hlt
        · intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepPartialCluster, updateFn_self, bootState]
            have hstL : ((stepPartialCluster n .none c j now rand inp k).stable j).log = (c.nodes j).log := by
              rw [hstabLog, hlogEq]
            have hstT : ((stepPartialCluster n .none c j now rand inp k).stable j).term = out.state.term := by
              rw [hstab_i]; exact hcore.2.1
            simp only [stepPartialCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte] at hstL hstT ⊢
            rw [hstL, hstT]
            exact ⟨(hnodes j).1, trivial, fun e he => UInt32.le_trans ((hnodes j).2.2 e he) hcore.1⟩
          · simp only [stepPartialCluster, updateFn_other _ _ hji]; exact hnodes j
        · intro src dst t' prevIdx prevTerm lc sa entries hmem
          simp only [stepPartialCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · exact hsent src dst t' prevIdx prevTerm lc sa entries hold
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx prevTerm lc sa entries (List.mem_of_mem_take hnew)
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · right
              refine ⟨out.state.log, by rw [hlogEq]; exact (hnodes src).1, ?_, hp, hinc⟩
              intro e he
              dsimp only [out] at he
              rw [htOut]
              rw [hlogEq] at he
              exact UInt32.le_trans ((hnodes src).2.2 e he) hcore.1
        · intro L k' e hL he
          obtain ⟨lid, hlid⟩ := htermOrig L k' e hL he
          exact ⟨lid, Or.inl hlid⟩
      · -- Case 2: leader appends `eNew` (then crashes in `partialStep`, so `nodes i` is follower with `stable i`)
        have hfresh : ∀ L e₂, blessed L → logEntryAt L ((c.nodes i).log.length + 1) = some e₂ → e₂.term ≠ eNew.term := by
          intro L e₂ hL he2 hteq
          rcases hcaseApp with ⟨hcandS, _⟩ | ⟨hleS, _⟩
          · obtain ⟨lid', hlid'⟩ := htermOrig L _ e₂ hL he2
            have heqLid : lid' = i :=
              election_safety_history hn hr' e₂.term lid' i (Or.inl hlid')
                (Or.inr ⟨rfl, hleadOut, htermOut.trans (heTerm.symm.trans hteq.symm)⟩)
            subst heqLid
            exact (hnoReCand e₂.term lid' hlid').2 ⟨hcandS, heTerm.symm.trans hteq.symm⟩
          · have hle := (hleadPref L ((c.nodes i).log.length + 1) e₂ i hL he2 hleS
              (heTerm.symm.trans hteq.symm)).1
            omega
        have hext := extend_blessed_pairwise hmatch hpref (hnodes i).1 hfresh
        let blessed' : List LogEntry → Prop := fun L => blessed L ∨ L = (c.nodes i).log ++ [eNew]
        have hstabLog : ((stepPartialCluster n .none c i now rand inp k).stable i).log = out.state.log := by
          rw [hstab_i, hwalEq]
          simp only [applyWalRecords, List.foldl_cons, List.foldl_nil, applyWalRecord]
          rw [(hnodes i).2.1, hlogEq]
        refine ⟨blessed', hext.1, hext.2, ?_, ?_, ?_, hclause6', ?_, ?_⟩
        · intro L k' e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
          · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            rcases hL with hL | rfl
            · exact hleadPref L k' e lid hL he hlr hlt
            · have hklen := (logEntryAt_some_le_length he).2
              simp only [List.length_append, List.length_singleton] at hklen
              by_cases hle : k' ≤ (c.nodes i).log.length
              · rw [logEntryAt_append_singleton_lt hle] at he
                rw [List.take_append_of_le_length hle]
                exact hleadPref _ k' e lid (hnodes i).1 he hlr hlt
              · have hkeq : k' = (c.nodes i).log.length + 1 := by omega
                subst hkeq
                rw [logEntryAt_append_singleton_eq] at he
                have : e = eNew := Option.some.inj he.symm
                subst this
                have heqLid : lid = i :=
                  election_safety_history hn hr' e.term lid i
                    (Or.inl (by
                      have hrec := reachable_electionInv hn hr
                      obtain ⟨_, _, _, _, _, _, hld, _⟩ := hrec
                      rw [← hlt]; exact hld lid hlr))
                    (Or.inr ⟨rfl, hleadOut, htermOut.trans heTerm.symm⟩)
                exact absurd heqLid hli
        · intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepPartialCluster, updateFn_self, bootState]
            have hstL : ((stepPartialCluster n .none c j now rand inp k).stable j).log = (c.nodes j).log ++ [eNew] := by
              rw [hstabLog, hlogEq]
            have hstT : ((stepPartialCluster n .none c j now rand inp k).stable j).term = (c.nodes j).term := by
              rw [hstab_i, hcore.2.1, htermOut]
            simp only [stepPartialCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte] at hstL hstT ⊢
            rw [hstL, hstT]
            refine ⟨Or.inr rfl, trivial, fun e he => ?_⟩
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with hold | rfl
            · exact (hnodes j).2.2 e hold
            · rw [heTerm]; exact UInt32.le_refl _
          · simp only [stepPartialCluster, updateFn_other _ _ hji]
            exact ⟨Or.inl (hnodes j).1, (hnodes j).2.1, (hnodes j).2.2⟩
        · intro src dst t' prevIdx prevTerm lc sa entries hmem
          simp only [stepPartialCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · rcases hsent src dst t' prevIdx prevTerm lc sa entries hold with
              rfl | ⟨L, hL, htm, hp, hinc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨L, Or.inl hL, htm, hp, hinc⟩
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx prevTerm lc sa entries (List.mem_of_mem_take hnew)
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · right
              refine ⟨out.state.log, Or.inr hlogEq, ?_, hp, hinc⟩
              intro e he
              rw [htOut, htermOut]
              rw [hlogEq, List.mem_append, List.mem_singleton] at he
              rcases he with hold | rfl
              · exact (hnodes src).2.2 e hold
              · rw [heTerm]; exact UInt32.le_refl _
        · intro L k' e hL he
          rcases hL with hL | rfl
          · obtain ⟨lid, hlid⟩ := htermOrig L k' e hL he
            exact ⟨lid, Or.inl hlid⟩
          · have hklen := (logEntryAt_some_le_length he).2
            simp only [List.length_append, List.length_singleton] at hklen
            by_cases hle : k' ≤ (c.nodes i).log.length
            · rw [logEntryAt_append_singleton_lt hle] at he
              obtain ⟨lid, hlid⟩ := htermOrig _ k' e (hnodes i).1 he
              exact ⟨lid, Or.inl hlid⟩
            · have hkeq : k' = (c.nodes i).log.length + 1 := by omega
              subst hkeq
              rw [logEntryAt_append_singleton_eq] at he
              have : e = eNew := Option.some.inj he.symm
              subst this
              exact ⟨i, Or.inr ⟨rfl, hleadOut, htermOut.trans heTerm.symm⟩⟩
        · intro L j e hL he hj
          rcases hL with hL | rfl
          · exact hlenBd L j e hL he hj
          · by_cases hjlt : j < (c.nodes i).log.length
            · rw [List.getElem?_append_left hjlt] at he
              exact hlenBd _ j e (hnodes i).1 he hj
            · have hjeq : j = (c.nodes i).log.length := by
                have : j < ((c.nodes i).log ++ [eNew]).length := getElem?_some_lt he
                simp at this; omega
              subst hjeq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at he
              subst he
              rcases hcaseApp with ⟨hcandS, _⟩ | ⟨_, hltCap⟩
              · by_cases hcapEq : (c.nodes i).log.length = maxLogEntries
                · rw [hcapEq, Nat.sub_self]; exact Nat.zero_le _
                · have hgtCap : maxLogEntries < (c.nodes i).log.length :=
                    Nat.lt_of_le_of_ne hj (Ne.symm hcapEq)
                  have hprevIdx : maxLogEntries ≤ (c.nodes i).log.length - 1 :=
                    Nat.le_sub_one_of_lt hgtCap
                  have hprevLt : (c.nodes i).log.length - 1 < (c.nodes i).log.length :=
                    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap) Nat.zero_lt_one
                  have hprevGet : (c.nodes i).log[(c.nodes i).log.length - 1]? =
                      some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) :=
                    List.getElem?_eq_getElem hprevLt
                  have hprevBd := hlenBd _ _ _ (hnodes i).1 hprevGet hprevIdx
                  have hprevLe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≤ (c.nodes i).term :=
                    (hnodes i).2.2 _ (List.getElem_mem hprevLt)
                  have hprevNe : ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt).term ≠ (c.nodes i).term := by
                    intro heqT
                    have hentry : logEntryAt (c.nodes i).log (c.nodes i).log.length =
                        some ((c.nodes i).log[(c.nodes i).log.length - 1]'hprevLt) := by
                      have hpos : 0 < (c.nodes i).log.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hgtCap
                      have heq : (c.nodes i).log.length = ((c.nodes i).log.length - 1) + 1 :=
                        (Nat.sub_add_cancel hpos).symm
                      conv => lhs; rw [heq]
                      exact hprevGet
                    obtain ⟨lid', hlid'⟩ := htermOrig _ _ _ (hnodes i).1 hentry
                    rw [heqT] at hlid'
                    have heqLid : lid' = i :=
                      election_safety_history hn hr' (c.nodes i).term lid' i (Or.inl hlid')
                        (Or.inr ⟨rfl, hleadOut, htermOut⟩)
                    subst heqLid
                    exact (hnoReCand (c.nodes lid').term lid' hlid').2 ⟨hcandS, rfl⟩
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
      · -- Case 3: follower merges `AppendEntries` in `partialStep`
        rw [hinp] at hvalid
        have hmergeRes : blessed out.state.log
            ∧ ((stepPartialCluster n .none c i now rand inp k).stable i).log = out.state.log
            ∧ (∀ e ∈ out.state.log, e.term ≤ out.state.term) := by
          rcases hsent fromNode i t prevIdx prevTerm lc sa entries hvalid with
            rfl | ⟨L_src, hblSrc, htmSrc, hprevSrc, hincSrc⟩
          · have hmNil : (mergeEntries (c.nodes i).log prevIdx []).1 = (c.nodes i).log := rfl
            have hwNil : (mergeEntries (c.nodes i).log prevIdx []).2.1 = [] := rfl
            rw [hlogEq, hmNil]
            refine ⟨(hnodes i).1, ?_, fun e he => ?_⟩
            · rw [hstab_i]
              rcases hwalOr with hwe | hwe
              · rw [hwe, hwNil]; exact (hnodes i).2.1
              · rw [hwe, hwNil]; simp [applyWalRecords, applyWalRecord, (hnodes i).2.1]
            · rw [htermOut]; exact UInt32.le_trans ((hnodes i).2.2 e he) hge
          · have hlenSrc : L_src.length ≤ maxLogEntries + 2 ^ 32 := blessed_length_lt hlenBd hblSrc
            have hlenEnt : prevIdx.toNat + entries.length ≤ L_src.length := by
              cases hne : entries.length with
              | zero =>
                  -- `entries = []`? Actually `entries` could be `[]` if `hsent` gave `Or.inr`!
                  -- Let's handle `entries = []` directly: if `prevIdx = 0` then `0 ≤ L_src.length`; else `prevIdx.toNat ≤ L_src.length`!
                  rcases hprevSrc with rfl | hps
                  · simp
                  · rw [logAt_eq_logEntryAt] at hps
                    cases h2 : logEntryAt L_src prevIdx.toNat with
                    | none => rw [h2] at hps; cases hps
                    | some e2 => have := (logEntryAt_some_le_length h2).2; omega
              | succ m =>
                  have hltm : m < entries.length := by omega
                  have hlast : entries[m]? = some (entries[m]'hltm) := List.getElem?_eq_getElem hltm
                  have hsrcLast := hincSrc m (entries[m]'hltm) hlast
                  have := getElem?_some_lt hsrcLast
                  omega
            have hbd64 : prevIdx.toNat + entries.length + 1 < UInt64.size := by
              change prevIdx.toNat + entries.length + 1 < 2 ^ 64
              unfold maxLogEntries at hlenSrc
              omega
            have hprevMatch : (c.nodes i).log.take prevIdx.toNat = L_src.take prevIdx.toNat
                ∧ prevIdx.toNat ≤ L_src.length := by
              rcases hprev with rfl | hpl
              · exact ⟨by simp, Nat.zero_le _⟩
              · rcases hprevSrc with h0 | hps
                · rw [h0] at hpl; simp [logAt] at hpl
                · rw [logAt_eq_logEntryAt] at hpl hps
                  cases h1 : logEntryAt (c.nodes i).log prevIdx.toNat with
                  | none => rw [h1] at hpl; cases hpl
                  | some e1 =>
                      cases h2 : logEntryAt L_src prevIdx.toNat with
                      | none => rw [h2] at hps; cases hps
                      | some e2 =>
                          rw [h1] at hpl; rw [h2] at hps
                          have hteq : e1.term = e2.term :=
                            (Option.some.inj hpl).trans (Option.some.inj hps).symm
                          exact ⟨hmatch _ _ (hnodes i).1 hblSrc prevIdx.toNat e1 e2 h1 h2 hteq,
                            (logEntryAt_some_le_length h2).2⟩
            have hms := mergeEntries_spec blessed hmatch (c.nodes i).log L_src (hnodes i).1 hblSrc
              prevIdx entries hbd64 hprevMatch hincSrc
            refine ⟨?_, ?_, ?_⟩
            · rw [hlogEq]
              rcases hms.1 with h1 | h2
              · rw [h1]; exact (hnodes i).1
              · rw [h2]; exact hpref L_src _ hblSrc
            · rw [hstab_i, hlogEq]
              rcases hwalOr with hwe | hwe
              · rw [hwe]; exact hms.2.1 (c.stable i) (hnodes i).2.1
              · rw [hwe]
                simp only [applyWalRecords, List.foldl_cons, applyWalRecord]
                exact hms.2.1 { (c.stable i) with term := t, votedFor := none } (hnodes i).2.1
            · intro e he
              rw [hlogEq] at he
              rw [htermOut]
              rcases hms.1 with h1 | h2
              · rw [h1] at he; exact UInt32.le_trans ((hnodes i).2.2 e he) hge
              · rw [h2] at he; exact htmSrc e (List.mem_of_mem_take he)
        refine ⟨blessed, hmatch, hpref, ?_, ?_, ?_, hclause6', ?_, hlenBd⟩
        · intro L k' e lid hL he hlr hlt
          by_cases hli : lid = i
          · subst hli; simp [stepPartialCluster, updateFn_self, bootState] at hlr
          · simp only [stepPartialCluster, updateFn_other _ _ hli] at hlr hlt ⊢
            exact hleadPref L k' e lid hL he hlr hlt
        · intro j
          by_cases hji : j = i
          · subst hji
            simp only [stepPartialCluster, updateFn_self, bootState]
            have hstL := hmergeRes.2.1
            have hstT : ((stepPartialCluster n .none c j now rand inp k).stable j).term = out.state.term := by
              rw [hstab_i]; exact hcore.2.1
            simp only [stepPartialCluster, updateFn_self, hns, Bool.false_eq_true, ↓reduceIte] at hstL hstT ⊢
            rw [hstL, hstT]
            exact ⟨hmergeRes.1, trivial, hmergeRes.2.2⟩
          · simp only [stepPartialCluster, updateFn_other _ _ hji]; exact hnodes j
        · intro src dst t' prevIdx' prevTerm' lc' sa' entries' hmem
          simp only [stepPartialCluster, addSends] at hmem
          rcases hmem with hold | ⟨rfl, hnew⟩
          · exact hsent src dst t' prevIdx' prevTerm' lc' sa' entries' hold
          · obtain ⟨htOut, hslice⟩ := handleOut_send_appendEntries { id := src, nodes := n, bug := .none }
              (c.nodes src) now rand inp dst t' prevIdx' prevTerm' lc' sa' entries' (List.mem_of_mem_take hnew)
            rcases hslice with rfl | ⟨hp, hinc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨out.state.log, hmergeRes.1, by rw [htOut]; exact hmergeRes.2.2, hp, hinc⟩
        · intro L k' e hL he
          obtain ⟨lid, hlid⟩ := htermOrig L k' e hL he
          exact ⟨lid, Or.inl hlid⟩

/-- Every reachable cluster under `bug = .none` (with `n ≤ 8`) satisfies `LogInv`. -/
theorem reachable_logInv {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) : LogInv n c := by
  obtain ⟨c₀, hinit, hsteps⟩ := h
  induction hsteps with
  | refl => exact logInv_initial hinit
  | @tail b _ hprev hstep ih =>
      exact logInv_step hn ⟨c₀, hinit, hprev⟩ ih hstep

-- ============================================================================
-- RAFT-2: Log Matching (RFC-0011)
-- ============================================================================

/-- RAFT-2 (`log_matching`, RFC-0011): if two nodes in a reachable cluster under `bug = .none`
    (with `n ≤ 8`) have an entry at 1-based index `k` with the same term `t`, then their logs
    agree on the entire prefix `take k`. -/
theorem log_matching {n : UInt8} (hn : n.toNat ≤ 8) {c : Cluster}
    (h : Reachable n .none c) (i j : NodeId) (k : Nat) (t : UInt32)
    (ht : (logEntryAt (c.nodes i).log k).map (·.term) = some t)
    (hu : (logEntryAt (c.nodes j).log k).map (·.term) = some t) :
    (c.nodes i).log.take k = (c.nodes j).log.take k := by
  obtain ⟨blessed, hmatch, _, _, hnodes, _, _, _, _⟩ := reachable_logInv hn h
  cases h1 : logEntryAt (c.nodes i).log k with
  | none => rw [h1] at ht; cases ht
  | some e₁ =>
      cases h2 : logEntryAt (c.nodes j).log k with
      | none => rw [h2] at hu; cases hu
      | some e₂ =>
          rw [h1] at ht; rw [h2] at hu
          have hteq : e₁.term = e₂.term := (Option.some.inj ht).trans (Option.some.inj hu).symm
          exact hmatch (c.nodes i).log (c.nodes j).log (hnodes i).1 (hnodes j).1 k e₁ e₂ h1 h2 hteq

end Bloodline.Proofs.Raft
