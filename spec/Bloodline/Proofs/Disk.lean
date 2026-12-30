import Bloodline.Disk

namespace Bloodline.Proofs.Disk

open Bloodline.Disk
open Bloodline.Random

private theorem byteAt_pad (img : Image) (k i : Nat) :
    byteAt (img ++ List.replicate k 0) i = byteAt img i := by
  unfold byteAt
  by_cases h : i < img.length
  · simp [List.getD, List.getElem?_append_left h]
  · simp only [List.getD, List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_replicate]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    split <;> rfl

private theorem applyFragment_outside (img : Image) (f : Fragment) (i : Nat) (h : ¬ f.covers i) :
    byteAt (applyFragment img f) i = byteAt img i := by
  unfold applyFragment
  split
  · rfl
  · simp only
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

private theorem applyFragment_covered (img : Image) (f : Fragment) (i : Nat) (h : f.covers i) :
    byteAt (applyFragment img f) i = f.bytes.getD (i - f.offset) 0 := by
  unfold Fragment.covers at h
  unfold applyFragment
  split
  · rename_i he; rw [he] at h; simp at h; omega
  · simp only
    generalize hb : img ++ List.replicate (f.offset + f.bytes.length - img.length) (0 : UInt8) = base
    have hlen : f.offset + f.bytes.length ≤ base.length := by rw [← hb]; simp; omega
    have ht : (base.take f.offset).length = f.offset := by simp; omega
    unfold byteAt
    simp only [List.getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), ht]

private theorem resolve_covers (f : Fragment) (t : Fate) (i : Nat) (h : (f.resolve t).covers i) :
    f.covers i := by
  cases t <;> simp_all [Fragment.resolve, Fragment.covers] <;> omega

private theorem resolve_byte (f : Fragment) (t : Fate) (i : Nat) (h : (f.resolve t).covers i) :
    (f.resolve t).bytes.getD (i - (f.resolve t).offset) 0 = f.bytes.getD (i - f.offset) 0 := by
  cases t with
  | keep => rfl
  | lose => simp [Fragment.resolve, Fragment.covers] at h; omega
  | tear n =>
    simp only [Fragment.resolve, Fragment.covers, List.length_take] at h ⊢
    simp only [List.getD]
    rw [List.getElem?_take_of_lt (by omega)]

/-- DISK-1: a crash never changes a byte that no unsynced write covers. -/
theorem crash_preserves_synced (s : File) (fate : Nat → Fate) (i : Nat)
    (h : ∀ f ∈ s.pending, ¬ f.covers i) :
    byteAt (s.crash fate).durable i = byteAt s.durable i := by
  unfold File.crash
  simp only
  suffices H : ∀ (l : List Fragment) (img : Image), (∀ f ∈ l, ¬ f.covers i) →
      byteAt (l.foldl applyFragment img) i = byteAt img i by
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
    rw [ih _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)),
      applyFragment_outside _ _ _ (hl f List.mem_cons_self)]

/-- DISK-2: immediately after fsync, a crash loses nothing. -/
theorem crash_after_fsync (s : File) (recordHistory : Bool) (fate : Nat → Fate) :
    ((s.fsync recordHistory).crash fate).durable = s.volatile := rfl

/-- DISK-3: a covered byte holds its durable value or a value some pending fragment wrote there. -/
theorem crash_byte_origin (s : File) (fate : Nat → Fate) (i : Nat) :
    byteAt (s.crash fate).durable i = byteAt s.durable i ∨
    ∃ f ∈ s.pending, f.covers i ∧
      byteAt (s.crash fate).durable i = f.bytes.getD (i - f.offset) 0 := by
  unfold File.crash
  simp only
  suffices H : ∀ (l : List Fragment) (img : Image),
      (byteAt (l.foldl applyFragment img) i = byteAt img i ∨
       ∃ g ∈ l, g.covers i ∧ byteAt (l.foldl applyFragment img) i = g.bytes.getD (i - g.offset) 0) by
    rcases H (s.pending.zipIdx.map (fun p => p.1.resolve (fate p.2))) s.durable with h | ⟨g, hg, hc, he⟩
    · exact Or.inl h
    · simp only [List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      exact Or.inr ⟨p.1, List.fst_mem_of_mem_zipIdx hp, resolve_covers _ _ _ hc,
        by rw [he, resolve_byte _ _ _ hc]⟩
  intro l
  induction l with
  | nil => intro img; exact Or.inl rfl
  | cons f t ih =>
    intro img
    simp only [List.foldl_cons]
    rcases ih (applyFragment img f) with h | ⟨g, hg, hc, he⟩
    · by_cases hf : f.covers i
      · exact Or.inr ⟨f, List.mem_cons_self, hf, by rw [h, applyFragment_covered _ _ _ hf]⟩
      · exact Or.inl (by rw [h, applyFragment_outside _ _ _ hf])
    · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hc, he⟩

/-- DISK-1 instantiated for the executable keyed-fate crash. -/
theorem crashKeyed_preserves_synced (s : File) (seed : UInt64) (filter : FaultFilter)
    (node : UInt8) (losePpm tearPpm : UInt32) (i : Nat)
    (h : ∀ f ∈ s.pending, ¬ f.covers i) :
    byteAt (s.crashKeyed seed filter node losePpm tearPpm).1.durable i = byteAt s.durable i :=
  crash_preserves_synced s (keyedFateAt s seed filter node losePpm tearPpm) i h

/-- DISK-2 instantiated for the executable keyed-fate crash. -/
theorem crashKeyed_after_fsync (s : File) (recordHistory : Bool) (seed : UInt64)
    (filter : FaultFilter) (node : UInt8) (losePpm tearPpm : UInt32) :
    ((s.fsync recordHistory).crashKeyed seed filter node losePpm tearPpm).1.durable = s.volatile :=
  crash_after_fsync s recordHistory (keyedFateAt (s.fsync recordHistory) seed filter node losePpm tearPpm)

/-- DISK-3 instantiated for the executable keyed-fate crash. -/
theorem crashKeyed_byte_origin (s : File) (seed : UInt64) (filter : FaultFilter)
    (node : UInt8) (losePpm tearPpm : UInt32) (i : Nat) :
    byteAt (s.crashKeyed seed filter node losePpm tearPpm).1.durable i = byteAt s.durable i ∨
    ∃ f ∈ s.pending, f.covers i ∧
      byteAt (s.crashKeyed seed filter node losePpm tearPpm).1.durable i = f.bytes.getD (i - f.offset) 0 :=
  crash_byte_origin s (keyedFateAt s seed filter node losePpm tearPpm) i

end Bloodline.Proofs.Disk
