import CommonwareMerkle.Check
import CommonwareSake.Window
import CommonwareSake.Draw
import CommonwareSake.Completion
import CommonwareSake.Sanity
import CommonwareSake.Binding
import CommonwareSake.Reach
import CommonwareSake.DialerAuth
import CommonwareSake.ListenerAuth
import CommonwareSake.SecretTranscript
import CommonwareSake.Confirmation
import CommonwareSake.Agreement
import CommonwareSake.Erasure
import CommonwareSake.Versions

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the theorems `<claim>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std

open Lean Elab Term in
/-- `claim_named% c`: the statement of the claim `c` over the universe parameters of `c`, by name.
Lean names the universes of a theorem stated with `claim%` in the order they occur, and
`#check_claims` maps them to the claim's by position; a claim with ten or more universes lists them
as `u_1, u_10, u_2, ...`, so its `holds` theorem declares them in that order and states this. -/
elab "claim_named% " c:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  ClaimCheck.statement c

namespace commonware_verification_sake.formal.claims
open commonware_verification_sake.formal

theorem listen_rejects_outside_window.holds.{u_1, u_10, u_2, u_3, u_4, u_5, u_6, u_7, u_8, u_9} :
    claim_named% listen_rejects_outside_window := by
  intros; apply listen_rejects_outside_window_true

theorem dial_rejects_outside_window.holds : claim% dial_rejects_outside_window := by
  intros; apply dial_rejects_outside_window_true

theorem listen_accepts_inside_window.holds : claim% listen_accepts_inside_window := by
  intros; apply listen_accepts_inside_window_true

theorem dial_accepts_inside_window.holds : claim% dial_accepts_inside_window := by
  intros; apply dial_accepts_inside_window_true

theorem listen_draws_after_verifying.holds : claim% listen_draws_after_verifying := by
  intros; apply listen_draws_after_verifying_true

theorem handshake_completes.holds : claim% handshake_completes := by
  intros; apply handshake_completes_true

theorem dial_accepts_only_listener.holds : claim% dial_accepts_only_listener := by
  intros; apply dial_accepts_only_listener_true

theorem listen_accepts_only_dialer.holds : claim% listen_accepts_only_dialer := by
  intros; apply listen_accepts_only_dialer_true

theorem listen_rejects_own_confirmation.holds : claim% listen_rejects_own_confirmation := by
  intros; apply listen_rejects_own_confirmation_true

theorem dial_rejects_other_transcript.holds : claim% dial_rejects_other_transcript := by
  intros; apply dial_rejects_other_transcript_true

theorem dialer_signature_binds.holds : claim% dialer_signature_binds := by
  intros; apply dialer_signature_binds_true

theorem listener_signature_binds.holds : claim% listener_signature_binds := by
  intros; apply listener_signature_binds_true

theorem roles_sign_different_transcripts.holds : claim% roles_sign_different_transcripts := by
  intros; apply roles_sign_different_transcripts_true

theorem handshake_reachable.holds : claim% handshake_reachable := by
  intros; apply handshake_reachable_true

theorem dialer_authentication.holds : claim% dialer_authentication := by
  intros; apply dialer_authentication_true

theorem listener_authentication.holds : claim% listener_authentication := by
  intros; apply listener_authentication_true

theorem dialer_secrecy.holds : claim% dialer_secrecy := by
  intros; apply dialer_secrecy_true

theorem listener_secrecy.holds : claim% listener_secrecy := by
  intros; apply listener_secrecy_true

theorem listener_key_confirmation.holds : claim% listener_key_confirmation := by
  intros; apply listener_key_confirmation_true

theorem injective_agreement.holds : claim% injective_agreement := by
  intros; apply injective_agreement_true

theorem erasure.holds : claim% erasure := by
  intros; apply erasure_true

theorem listener_rejects_other_version.holds : claim% listener_rejects_other_version := by
  intros; apply listener_rejects_other_version_true

theorem dialer_rejects_other_version.holds : claim% dialer_rejects_other_version := by
  intros; apply dialer_rejects_other_version_true

end commonware_verification_sake.formal.claims
