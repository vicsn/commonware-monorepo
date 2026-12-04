import CommonwareMerkle.Check
import CommonwareQmdb.Holds

/-! # What is proved

Every function of the Rust modules `spec::claims` (`storage/src/qmdb/floor/spec/claims.rs`) `index_spec::claims` (`storage/src/index/spec/claims.rs`) and `ordered::spec::claims`
(`storage/src/qmdb/current/ordered/spec/claims.rs`), extracted by Aeneas, returns `true` on every input. `#check_claims` (`CommonwareMerkle/Check.lean`,
shared with the Merkle verification and independent of this code) fails unless each claim has a
proof of exactly that, using only Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [floor_walk]
of commonware_verification_qmdb.spec.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.spec.claims

/--
info: checked the claims [chain_visits, held_after, translated_get]
of commonware_verification_qmdb.index_spec.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.index_spec.claims

/--
info: checked the claims [exclusion_complete, exclusion_sound]
of commonware_verification_qmdb.ordered.spec.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.ordered.spec.claims
