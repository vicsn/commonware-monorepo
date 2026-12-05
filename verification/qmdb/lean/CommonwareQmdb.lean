import CommonwareVerification.Check
import CommonwareQmdb.Holds

/-! # What is proved

Every function of the Rust modules `formal::claims` (`storage/src/qmdb/floor/formal/claims.rs`) `index_formal::claims` (`storage/src/index/formal/claims.rs`) and `ordered::formal::claims`
(`storage/src/qmdb/current/ordered/formal/claims.rs`), extracted by Aeneas, returns `true` on every input. `#check_claims` (`CommonwareVerification/Check.lean`,
shared by every verification target and independent of this code) fails unless each claim has a
proof of exactly that, using only Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [decide_passes_one, exhaust_within, reach_stops_at, walk_starts]
of commonware_verification_qmdb.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.formal.claims

/--
info: checked the claims [chain_visits, insert_appends, update_replaces]
of commonware_verification_qmdb.index_formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.index_formal.claims

/--
info: checked the claims [exclusion_complete, exclusion_sound]
of commonware_verification_qmdb.ordered.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_qmdb.ordered.formal.claims
