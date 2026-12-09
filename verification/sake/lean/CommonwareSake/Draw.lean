module
public import CommonwareSake.Hashed

/-! # A listener draws its ephemeral secret only after the dialer's signature verifies

Proves `listen_draws_after_verifying` of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

theorem listen_draws_after_verifying_true (law : Lawful HI A h) (input : formal.claims.inputs.ListenDrawsAfterVerifying) :
    formal.claims.listen_draws_after_verifying HI A h input = RustM.ok true := by
  obtain ⟨⟨early, transcript, now, window, signer, fresh⟩, peer, msg⟩ := input
  simp only [formal.claims.listen_draws_after_verifying, formal.environment.harness.listen_rejects_syn,
    clone_ok, terms_copy_ok, bind_ok, hlisten_start_eq law, formal.environment.harness.rejects_syn,
    hlisten_start_unavailable law]
  unfold hListenStart
  split_ifs <;> simp_all

end
end commonware_verification_sake.formal
