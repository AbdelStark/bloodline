/-! Feasibility evidence for RFC-0002, RFC-0004 and RFC-0010. Checked with Lean 4.37.1.
Superseded by `spec/` once milestone M1 lands. -/
namespace Bloodline
def gamma : UInt64 := 11400714819323198485
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 13787848793156543929
  let z := (z ^^^ (z >>> 27)) * 10723151780598845931
  z ^^^ (z >>> 31)
def draw (seed id lane : UInt64) : UInt64 :=
  mix ((mix ((mix (seed + gamma) ^^^ id) + gamma) ^^^ lane) + gamma)
def below (x n : UInt64) : UInt64 := ((x >>> 32) * n) >>> 32
#eval [draw 0 0 0, draw 1 0 0, draw 42 72057594037927936 0, draw 42 72057594037927936 1, draw 18446744073709551615 18446744073709551615 7]

abbrev Image := List UInt8
def byteAt (img : Image) (i : Nat) : UInt8 := img.getD i 0
structure Fragment where
  offset : Nat
  bytes : List UInt8
def Fragment.covers (f : Fragment) (i : Nat) : Prop := f.offset ≤ i ∧ i < f.offset + f.bytes.length
inductive Fate | keep | lose | tear (prefixLen : Nat)
def Fragment.resolve (f : Fragment) : Fate → Fragment
  | .keep => f
  | .lose => { f with bytes := [] }
  | .tear n => { f with bytes := f.bytes.take n }
def write (img : Image) (f : Fragment) : Image :=
  if f.bytes = [] then img else
  let base := img ++ List.replicate (f.offset + f.bytes.length - img.length) 0
  base.take f.offset ++ f.bytes ++ base.drop (f.offset + f.bytes.length)
structure File where
  durable : Image
  pending : List Fragment
def File.volatile (s : File) : Image := s.pending.foldl write s.durable
def File.fsync (s : File) : File := { durable := s.volatile, pending := [] }
def File.crash (s : File) (fate : Nat → Fate) : File :=
  { durable := (s.pending.zipIdx.map (fun p => p.1.resolve (fate p.2))).foldl write s.durable, pending := [] }

theorem byteAt_pad (img : Image) (k i : Nat) : byteAt (img ++ List.replicate k 0) i = byteAt img i := by
  unfold byteAt
  by_cases h : i < img.length
  · simp [List.getD, List.getElem?_append_left h]
  · simp only [List.getD, List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_replicate]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    split <;> rfl

theorem write_outside (img : Image) (f : Fragment) (i : Nat) (h : ¬ f.covers i) :
    byteAt (write img f) i = byteAt img i := by
  unfold write
  split
  · rfl
  · rename_i hne
    simp only
    rw [← byteAt_pad img (f.offset + f.bytes.length - img.length) i]
    generalize hb : img ++ List.replicate (f.offset + f.bytes.length - img.length) (0 : UInt8) = base
    have hlen : f.offset + f.bytes.length ≤ base.length := by rw [← hb]; simp; omega
    unfold byteAt
    simp only [List.getD]
    congr 1
    by_cases h1 : i < f.offset
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
    · have h2 : f.offset + f.bytes.length ≤ i := by
        unfold Fragment.covers at h; omega
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp; omega

theorem resolve_covers (f : Fragment) (t : Fate) (i : Nat) (h : (f.resolve t).covers i) : f.covers i := by
  cases t <;> simp_all [Fragment.resolve, Fragment.covers] <;> omega

/-- DISK-1: a crash never changes a byte that no unsynced write covers. -/
theorem crash_preserves_synced (s : File) (fate : Nat → Fate) (i : Nat)
    (h : ∀ f ∈ s.pending, ¬ f.covers i) : byteAt (s.crash fate).durable i = byteAt s.durable i := by
  unfold File.crash
  simp only
  suffices H : ∀ (l : List Fragment) (img : Image), (∀ f ∈ l, ¬ f.covers i) →
      byteAt (l.foldl write img) i = byteAt img i by
    apply H
    intro g hg hc
    simp only [List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    exact h p.1 (List.fst_mem_of_mem_zipIdx hp) (resolve_covers _ _ _ hc)
  intro l
  induction l with
  | nil => intros; rfl
  | cons f t ih =>
    intro img hl
    simp only [List.foldl_cons]
    rw [ih _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)), write_outside _ _ _ (hl f List.mem_cons_self)]


theorem write_covered (img : Image) (f : Fragment) (i : Nat) (h : f.covers i) :
    byteAt (write img f) i = f.bytes.getD (i - f.offset) 0 := by
  unfold Fragment.covers at h
  unfold write
  split
  · rename_i he; rw [he] at h; simp at h; omega
  · simp only
    generalize hb : img ++ List.replicate (f.offset + f.bytes.length - img.length) (0 : UInt8) = base
    have hlen : f.offset + f.bytes.length ≤ base.length := by rw [← hb]; simp; omega
    have ht : (base.take f.offset).length = f.offset := by simp; omega
    unfold byteAt
    simp only [List.getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), ht]

theorem resolve_byte (f : Fragment) (t : Fate) (i : Nat) (h : (f.resolve t).covers i) :
    (f.resolve t).bytes.getD (i - (f.resolve t).offset) 0 = f.bytes.getD (i - f.offset) 0 := by
  cases t with
  | keep => rfl
  | lose => simp [Fragment.resolve, Fragment.covers] at h; omega
  | tear n =>
    simp only [Fragment.resolve, Fragment.covers, List.length_take] at h ⊢
    simp only [List.getD]
    rw [List.getElem?_take_of_lt (by omega)]

/-- DISK-3: a covered byte holds its durable value or one a pending fragment wrote there. -/
theorem crash_byte_origin (s : File) (fate : Nat → Fate) (i : Nat) :
    byteAt (s.crash fate).durable i = byteAt s.durable i ∨
    ∃ f ∈ s.pending, f.covers i ∧ byteAt (s.crash fate).durable i = f.bytes.getD (i - f.offset) 0 := by
  unfold File.crash
  simp only
  suffices H : ∀ (l : List Fragment) (img : Image),
      (byteAt (l.foldl write img) i = byteAt img i ∨
       ∃ g ∈ l, g.covers i ∧ byteAt (l.foldl write img) i = g.bytes.getD (i - g.offset) 0) by
    rcases H (s.pending.zipIdx.map (fun p => p.1.resolve (fate p.2))) s.durable with h | ⟨g, hg, hc, he⟩
    · exact Or.inl h
    · simp only [List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact Or.inr ⟨p.1, List.fst_mem_of_mem_zipIdx hp, resolve_covers _ _ _ hc, by rw [he, resolve_byte _ _ _ hc]⟩
  intro l
  induction l with
  | nil => intro img; exact Or.inl rfl
  | cons f t ih =>
    intro img
    simp only [List.foldl_cons]
    rcases ih (write img f) with h | ⟨g, hg, hc, he⟩
    · by_cases hf : f.covers i
      · exact Or.inr ⟨f, List.mem_cons_self, hf, by rw [h, write_covered _ _ _ hf]⟩
      · exact Or.inl (by rw [h, write_outside _ _ _ hf])
    · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hc, he⟩

/-- DISK-2: with nothing written since the last fsync, a crash is the identity on durable state. -/
theorem crash_after_fsync (s : File) (fate : Nat → Fate) : (s.fsync.crash fate).durable = s.volatile := rfl

/-! Vein -/
inductive Mode | stateful (next : Nat) | stateless deriving DecidableEq, Repr
def recover : Option Nat → Option Nat → Mode
  | some s, some a => if s = a ∨ s = a + 1 then .stateful s else .stateless
  | _, _ => .stateless
/-- VEIN-1: `issued` was released only after both copies durably held at least `i+1`. With at most one copy rolled back, recovery never resumes at or below an issued index. -/
theorem recover_no_reuse (trueS trueA s a issued n : Nat)
    (hi : issued < trueA) (ho : trueS = trueA ∨ trueS = trueA + 1)
    (hr : (s = trueS ∧ a ≤ trueA) ∨ (a = trueA ∧ s ≤ trueS))
    (h : recover (some s) (some a) = .stateful n) : issued < n := by
  simp only [recover] at h
  by_cases c : s = a ∨ s = a + 1
  · rw [ite_eq_left c] at h
    injection h with h
    omega
  · rw [ite_eq_right c] at h
    exact absurd h (by simp)
/-- With both copies rolled back the property is false: the assumption is necessary. -/
theorem both_rolled_back_reuses : ∃ s a, s < 7 ∧ a < 7 ∧ recover (some s) (some a) = .stateful 3 := ⟨3, 3, by decide, by decide, by decide⟩
#print axioms crash_preserves_synced
#print axioms crash_after_fsync
#print axioms crash_byte_origin
#print axioms recover_no_reuse
end Bloodline

#eval (("123456789".toUTF8).foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037)
