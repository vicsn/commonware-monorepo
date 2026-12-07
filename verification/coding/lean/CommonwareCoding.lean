import CommonwareVerification.Check
import CommonwareCoding.Holds

/-! # What is proved

Every function of the Rust module `formal::claims` (`coding/src/reed_solomon/formal/claims.rs`),
extracted by Aeneas, returns `true` on every input, for every implementation of its traits whose
functions return. `#check_claims` (`CommonwareVerification/Check.lean`, shared by every verification
target and independent of this code) fails unless each claim has a proof of exactly that, using
only Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [check_binds,
 decode_commits_canonically,
 decode_ignores_order,
 decode_rejects_duplicates,
 decode_rejects_other_commitments,
 decodes_agree,
 decoding_is_all_or_nothing,
 encoded_shards_check,
 encoded_shards_decode,
 forged_codeword_fails]
of commonware_verification_coding.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_coding.formal.claims
