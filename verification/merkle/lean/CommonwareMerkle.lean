import CommonwareVerification.Check
import CommonwareMerkle.Holds

/-! # What is proved

Every function of the Rust modules `merkle::formal::claims` (`storage/src/merkle/formal/claims.rs`)
and `qmdb::formal::claims` (`storage/src/qmdb/formal/claims.rs`), extracted by Aeneas, returns
`true` on every input, for every implementation of its traits whose functions
return. `#check_claims` (`CommonwareVerification/Check.lean` in `verification/lean`, independent of this code) fails unless
each claim has a proof of exactly that, using only Lean's standard axioms. The proofs it checks
need no review.
-/

/--
info: checked the claims [binding, completeness, multi_binding, multi_completeness, range_binding, root_binding, single_range]
of commonware_verification_merkle.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_merkle.formal.claims

/--
info: checked the claims [commit_binding, fixed_injective, value_binding, variable_injective]
of commonware_verification_merkle.qmdb_formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_merkle.qmdb_formal.claims
