import CommonwareVerification.Check
import CommonwareSake.Holds

/-! # What is proved

Every function of the Rust module `formal::claims`
(`cryptography/src/handshake/sake/formal/claims.rs`), extracted by Aeneas, returns `true` on every
input, for every implementation of its traits whose functions return. `#check_claims`
(`CommonwareVerification/Check.lean`, shared by every verification target and independent of this code)
fails unless each claim has a proof of exactly that, using only Lean's standard axioms. The proofs
it checks need no review.
-/

/--
info: checked the claims [dial_accepts_only,
 dialer_authentication,
 dialer_rejects_other_version,
 dialer_secrecy,
 dialer_signature_binds,
 erasure,
 handshake_completes,
 handshake_reachable,
 injective_agreement,
 listen_accepts_only,
 listen_draws_after_verifying,
 listener_authentication,
 listener_key_confirmation,
 listener_rejects_other_version,
 listener_rejects_reencoded_key,
 listener_secrecy,
 listener_signature_binds,
 roles_sign_different_transcripts,
 steps_reject_low_order]
of commonware_verification_sake.formal.claims
-/
#guard_msgs in
#check_claims commonware_verification_sake.formal.claims
