import Bloodline

namespace Bloodline.Audit

/-- Baseline theorem verified by the axiom audit until model proofs land. -/
theorem package_builds : True := trivial

#print axioms Bloodline.Audit.package_builds
#print axioms Bloodline.Random.below_lt
#print axioms Bloodline.Config.decode_encode
#print axioms Bloodline.Proofs.Disk.crash_preserves_synced
#print axioms Bloodline.Proofs.Disk.crash_after_fsync
#print axioms Bloodline.Proofs.Disk.crash_byte_origin
#print axioms Bloodline.Proofs.Disk.crashKeyed_preserves_synced
#print axioms Bloodline.Proofs.Disk.crashKeyed_after_fsync
#print axioms Bloodline.Proofs.Disk.crashKeyed_byte_origin
#print axioms Bloodline.Proofs.Vein.recover_no_reuse
#print axioms Bloodline.Proofs.Vein.both_rolled_back_reuses
#print axioms Bloodline.Proofs.Vein.vein_issued_strictly_increasing
#print axioms Bloodline.Proofs.Vein.vein_no_reuse
#print axioms Bloodline.Proofs.Raft.handle_shape
#print axioms Bloodline.Proofs.Raft.handleOut_hardState_and_term
#print axioms Bloodline.Proofs.Raft.reachable_stateMatchesStable
#print axioms Bloodline.Proofs.Raft.reachable_stable_term_mono
#print axioms Bloodline.Proofs.Raft.majority_intersection
#print axioms Bloodline.Proofs.Raft.election_safety
#print axioms Bloodline.Proofs.Raft.election_safety_history
#print axioms Bloodline.Proofs.Raft.log_matching
#print axioms Bloodline.Proofs.Raft.leader_completeness
#print axioms Bloodline.Proofs.Raft.voteAmnesia_yields_two_leaders

end Bloodline.Audit
