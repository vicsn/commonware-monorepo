import CommonwareMerkle.Check
import CommonwareQmdb.Holds

/-! # What is proved

Every function of the Rust module `spec::claims` (`storage/src/qmdb/floor/spec/claims.rs`),
extracted by Aeneas, returns `true` on every input. `#check_claims` (`CommonwareMerkle/Check.lean`,
shared with the Merkle verification and independent of this code) fails unless each claim has a
proof of exactly that, using only Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [floor_walk]
of commonware_verification_qmdb.spec.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.spec.claims
