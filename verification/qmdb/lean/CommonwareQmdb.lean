import CommonwareVerification.Check
import CommonwareQmdb.Holds

/-! # What is proved

Every function of the Rust modules `qmdb::floor::formal::claims` (`storage/src/qmdb/floor/formal/claims.rs`), `index::formal::claims` (`storage/src/index/formal/claims.rs`) and `qmdb::current::ordered::formal::claims`
(`storage/src/qmdb/current/ordered/formal/claims.rs`) of `commonware-storage`, extracted by Aeneas, returns `true` on every input. `#check_claims` (`CommonwareVerification/Check.lean`,
shared by every verification target and independent of this code) fails unless each claim has a
proof of exactly that, using only Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [walk_keeps_floor]
of commonware_storage.qmdb.floor.formal.claims
-/
#guard_msgs in
#check_claims commonware_storage.qmdb.floor.formal.claims

/--
info: checked the claims [chain_visits, insert_appends, update_replaces]
of commonware_storage.index.formal.claims
-/
#guard_msgs in
#check_claims commonware_storage.index.formal.claims

/--
info: checked the claims [exclusion_complete, exclusion_sound]
of commonware_storage.qmdb.current.ordered.formal.claims
-/
#guard_msgs in
#check_claims commonware_storage.qmdb.current.ordered.formal.claims
