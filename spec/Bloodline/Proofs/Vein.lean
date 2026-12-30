import Bloodline.Vein.Step

namespace Bloodline.Proofs.Vein

open Bloodline.Vein

/-- VEIN-1: `issued` was released only after both copies durably held at least `issued + 1`.
With at most one copy rolled back (ASM-ANCHOR), recovery never resumes at or below an issued index. -/
theorem recover_no_reuse (trueS trueA s a issued n : Nat)
    (hi : issued < trueA)
    (ho : trueS = trueA ∨ trueS = trueA + 1)
    (hr : (s = trueS ∧ a ≤ trueA) ∨ (a = trueA ∧ s ≤ trueS))
    (h : recover (some s) (some a) = .stateful n) : issued < n := by
  simp only [recover] at h
  by_cases c : s = a ∨ s = a + 1
  · rw [ite_eq_left c] at h
    injection h with h
    omega
  · rw [ite_eq_right c] at h
    exact absurd h (by simp)

/-- Counterexample showing ASM-ANCHOR is necessary: if both copies are rolled back, reuse occurs. -/
theorem both_rolled_back_reuses :
    ∃ s a, s < 7 ∧ a < 7 ∧ recover (some s) (some a) = .stateful 3 :=
  ⟨3, 3, by decide, by decide, by decide⟩

/-- Local reflexive-transitive closure (no Mathlib dependency). -/
inductive ReflTransGen {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl : ∀ a, ReflTransGen R a a
  | tail : ∀ {a b c}, ReflTransGen R a b → R b c → ReflTransGen R a c

/-- A list of natural numbers is strictly decreasing (newest issued index at head). -/
def StrictlyDecreasing : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y < x) ∧ StrictlyDecreasing xs

/-- Abstract run state of one Vein signer over issue, crash, and single-copy rollback steps. -/
structure RunState where
  mode   : Mode
  trueS  : Nat
  trueA  : Nat
  issued : List Nat

/-- Provisioned initial state after `HighWater 0` is synced to both copies. -/
def Initial (r : RunState) : Prop :=
  r = { mode := .stateful 0, trueS := 0, trueA := 0, issued := [] }

/-- One step of a Vein signer under ASM-ANCHOR (at most one copy rolled back per recovery). -/
inductive RunStep : RunState → RunState → Prop where
  /-- Issue index `n`: sync state to `n+1`, sync anchor to `n+1`, advance to `stateful (n+1)`. -/
  | issue {r : RunState} {n : Nat}
      (hm : r.mode = .stateful n) :
      RunStep r { mode := .stateful (n + 1), trueS := n + 1, trueA := n + 1, issued := n :: r.issued }
  /-- Crash between state sync (`n+1`) and anchor sync (still `r.trueA`), then recover under ASM-ANCHOR. -/
  | crashMidIssue {r : RunState} {n s a : Nat}
      (hm : r.mode = .stateful n)
      (ha : r.trueA = n)
      (hr : (s = n + 1 ∧ a ≤ n) ∨ (a = n ∧ s ≤ n + 1)) :
      RunStep r { mode := recover (some s) (some a), trueS := n + 1, trueA := n, issued := r.issued }
  /-- Crash and recover from any state under ASM-ANCHOR (single-copy rollback). -/
  | crashRecover {r : RunState} {s a : Nat}
      (hr : (s = r.trueS ∧ a ≤ r.trueA) ∨ (a = r.trueA ∧ s ≤ r.trueS)) :
      RunStep r { r with mode := recover (some s) (some a) }
  /-- Crash with a missing/retired copy or capacity exhaustion: permanently enter stateless mode. -/
  | retire {r : RunState} :
      RunStep r { r with mode := .stateless }

def RunReachable (r : RunState) : Prop :=
  ∃ r₀, Initial r₀ ∧ ReflTransGen RunStep r₀ r

/-- Inductive invariant linking persistent high-water marks, active mode, and issued history. -/
private structure RunInv (r : RunState) : Prop where
  order   : r.trueS = r.trueA ∨ r.trueS = r.trueA + 1
  bounded : ∀ x ∈ r.issued, x < r.trueA
  modeOk  : match r.mode with
            | .stateful n => n ≥ r.trueA ∧ (∀ x ∈ r.issued, x < n)
            | .stateless  => True
  strict  : StrictlyDecreasing r.issued

private theorem inv_initial {r : RunState} (h : Initial r) : RunInv r := by
  subst h
  exact {
    order := Or.inl rfl
    bounded := by intro x hx; cases hx
    modeOk := ⟨Nat.le_refl 0, by intro x hx; cases hx⟩
    strict := trivial
  }

private theorem inv_step {r r' : RunState} (hinv : RunInv r) (hstep : RunStep r r') : RunInv r' := by
  cases hstep with
  | issue hm =>
      rename_i n
      have hmode := hinv.modeOk
      rw [hm] at hmode
      obtain ⟨hge, hltAll⟩ := hmode
      refine {
        order := Or.inl rfl
        bounded := ?_
        modeOk := ?_
        strict := ?_
      }
      · intro x hx
        dsimp
        cases hx with
        | head => omega
        | tail _ hmem =>
            have hxlt := hltAll x hmem
            omega
      · refine ⟨Nat.le_refl (n + 1), ?_⟩
        intro x hx
        cases hx with
        | head => omega
        | tail _ hmem =>
            have hxlt := hltAll x hmem
            omega
      · refine ⟨?_, hinv.strict⟩
        intro y hy
        exact hltAll y hy
  | crashMidIssue hm ha hr =>
      rename_i n s a
      refine {
        order := Or.inr rfl
        bounded := by
          intro x hx
          dsimp
          have hxlt := hinv.bounded x hx
          omega
        modeOk := ?_
        strict := hinv.strict
      }
      cases hrec : recover (some s) (some a) with
      | stateless => trivial
      | stateful m =>
          have hge : m ≥ n := by
            simp only [recover] at hrec
            by_cases c : s = a ∨ s = a + 1
            · rw [ite_eq_left c] at hrec
              injection hrec with hrec
              omega
            · rw [ite_eq_right c] at hrec
              exact absurd hrec (by simp)
          refine ⟨hge, ?_⟩
          intro x hx
          exact recover_no_reuse (n + 1) n s a x m
            (by have := hinv.bounded x hx; omega)
            (Or.inr rfl)
            hr
            hrec
  | crashRecover hr =>
      rename_i s a
      refine {
        order := hinv.order
        bounded := hinv.bounded
        modeOk := ?_
        strict := hinv.strict
      }
      cases hrec : recover (some s) (some a) with
      | stateless => trivial
      | stateful m =>
          have hge : m ≥ r.trueA := by
            simp only [recover] at hrec
            by_cases c : s = a ∨ s = a + 1
            · rw [ite_eq_left c] at hrec
              injection hrec with hrec
              have ho := hinv.order
              omega
            · rw [ite_eq_right c] at hrec
              exact absurd hrec (by simp)
          refine ⟨hge, ?_⟩
          intro x hx
          exact recover_no_reuse r.trueS r.trueA s a x m (hinv.bounded x hx) hinv.order hr hrec
  | retire =>
      exact {
        order := hinv.order
        bounded := hinv.bounded
        modeOk := trivial
        strict := hinv.strict
      }

private theorem inv_reachable {r : RunState} (h : RunReachable r) : RunInv r := by
  obtain ⟨r₀, hinit, hsteps⟩ := h
  induction hsteps with
  | refl => exact inv_initial hinit
  | tail _ hstep ih => exact inv_step ih hstep

/-- VEIN-2: along every reachable run of issue, crash, and single-copy rollback steps,
the issued indices (newest at head) are strictly decreasing, i.e., issued in strictly increasing order. -/
theorem vein_issued_strictly_increasing {r : RunState} (h : RunReachable r) :
    StrictlyDecreasing r.issued :=
  (inv_reachable h).strict

/-- Corollary of VEIN-2: no index is ever issued twice in any reachable run under ASM-ANCHOR. -/
theorem vein_no_reuse {r : RunState} (h : RunReachable r) :
    r.issued.Nodup := by
  have hdec := vein_issued_strictly_increasing h
  suffices ∀ l : List Nat, StrictlyDecreasing l → l.Nodup from this r.issued hdec
  intro l hl
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hlt, hxs⟩ := hl
      refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hmem
      exact Nat.lt_irrefl x (hlt x hmem)

end Bloodline.Proofs.Vein
