import CommonwareVerification.Check
import CommonwareReedSolomon.Holds

/-! # What is proved

Every function of the Rust module `formal::claims`
(`cryptography/src/reed_solomon/formal/claims.rs`), extracted by Aeneas, returns `true` on every
input. `#check_claims` (`CommonwareVerification/Check.lean`, shared by every verification target
and independent of this code) fails unless each claim has a proof of exactly that, using only
Lean's standard axioms. The proofs it checks need no review.
-/

/--
info: checked the claims [add_mod_and_sub_mod_are_modular,
 cantor_basis_is_cantor,
 cantor_basis_is_independent,
 cantor_basis_is_linear,
 chunk_mul_add_is_elementwise,
 chunk_mul_is_elementwise,
 exp_inverts_log,
 exp_is_power_of_x,
 log_inverts_exp,
 mul16_is_mul,
 mul_adds_logarithms,
 mul_distributes_over_xor,
 mul_is_polynomial_mul,
 nonzero_has_inverse]
of commonware_verification_reed_solomon.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_reed_solomon.formal.claims
