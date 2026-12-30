import Bloodline.Proofs.Raft.System

namespace Bloodline.Proofs.Raft

open Bloodline.Engine
open Bloodline.Raft

/-- Concrete 7-step trace under `bug = .voteAmnesia` on a 3-node cluster reaching
    two simultaneous leaders (nodes 0 and 1) in term 1 (RFC-0011#testing-strategy, TEST-2). -/
private def vaRand : Nat → Nat := fun _ => 0

private def c1 : Cluster :=
  stepInputCluster 3 .voteAmnesia emptyCluster 0 200000 vaRand (.timer timerElection)

private def c2 : Cluster :=
  stepInputCluster 3 .voteAmnesia c1 1 200000 vaRand (.timer timerElection)

private def c3 : Cluster :=
  stepInputCluster 3 .voteAmnesia c2 2 200000 vaRand (.msg 0 (.requestVote 1 0 0))

private def c4 : Cluster :=
  { c3 with nodes := updateFn c3.nodes 2 (bootState (c3.stable 2)) }

private def c5 : Cluster :=
  stepInputCluster 3 .voteAmnesia c4 2 200000 vaRand (.msg 1 (.requestVote 1 0 0))

private def c6 : Cluster :=
  stepInputCluster 3 .voteAmnesia c5 0 200000 vaRand (.msg 2 (.voteReply 1 true))

private def c7 : Cluster :=
  stepInputCluster 3 .voteAmnesia c6 1 200000 vaRand (.msg 2 (.voteReply 1 true))

private theorem step01 : Step 3 .voteAmnesia emptyCluster c1 :=
  Step.input 0 200000 vaRand (.timer timerElection) (by decide) trivial

private theorem step12 : Step 3 .voteAmnesia c1 c2 :=
  Step.input 1 200000 vaRand (.timer timerElection) (by decide) trivial

private theorem step23 : Step 3 .voteAmnesia c2 c3 :=
  Step.input 2 200000 vaRand (.msg 0 (.requestVote 1 0 0)) (by decide)
    (Or.inl (Or.inr ⟨rfl, by decide⟩))

private theorem step34 : Step 3 .voteAmnesia c3 c4 :=
  Step.crash 2 (by decide)

private theorem step45 : Step 3 .voteAmnesia c4 c5 :=
  Step.input 2 200000 vaRand (.msg 1 (.requestVote 1 0 0)) (by decide)
    (Or.inl (Or.inr ⟨rfl, by decide⟩))

private theorem step56 : Step 3 .voteAmnesia c5 c6 :=
  Step.input 0 200000 vaRand (.msg 2 (.voteReply 1 true)) (by decide)
    (Or.inl (Or.inr ⟨rfl, by decide⟩))

private theorem step67 : Step 3 .voteAmnesia c6 c7 :=
  Step.input 1 200000 vaRand (.msg 2 (.voteReply 1 true)) (by decide)
    (Or.inl (Or.inr ⟨rfl, by decide⟩))

/-- Negative non-vacuity theorem (TEST-2, RFC-0011): using `Step` and `Reachable` unchanged,
    with `bug = .voteAmnesia` on a 3-node cluster, there exists a reachable cluster with two
    distinct simultaneous leaders in the same term. -/
theorem voteAmnesia_yields_two_leaders :
    ∃ c : Cluster, Reachable 3 .voteAmnesia c
      ∧ ∃ (i j : NodeId), i ≠ j
        ∧ (c.nodes i).role = .leader
        ∧ (c.nodes j).role = .leader
        ∧ (c.nodes i).term = (c.nodes j).term := by
  refine ⟨c7, ⟨emptyCluster, emptyCluster_initial, ?_⟩, 0, 1, by decide, ?_, ?_, ?_⟩
  · exact ReflTransGen.tail
      (ReflTransGen.tail
        (ReflTransGen.tail
          (ReflTransGen.tail
            (ReflTransGen.tail
              (ReflTransGen.tail
                (ReflTransGen.tail (ReflTransGen.refl emptyCluster) step01)
                step12)
              step23)
            step34)
          step45)
        step56)
      step67
  · decide
  · decide
  · decide

end Bloodline.Proofs.Raft
