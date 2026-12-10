module
public import CommonwareSake.Kex

/-! # A listener draws its ephemeral secret only after the dialer's signature verifies

Proves `listen_draws_after_verifying` of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : rules.Exchange K Term Term Std.Usize} {k : K}

theorem listen_draws_after_verifying_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.ListenDrawsAfterVerifying) :
    formal.claims.listen_draws_after_verifying HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨early, transcript, now, window, signer, fresh⟩, peer, msg⟩ := input
  simp only [formal.claims.listen_draws_after_verifying, listen_context_ok,
    clone_ok, bind_ok, klisten_start_eq law kl, formal.environment.harness.rejects_syn,
    klisten_start_unavailable law]
  unfold kListenStart
  rcases hr : exchF kl (listenSignedK early transcript now signer peer (pubF kl fresh) msg) fresh
    msg.epk with ⟨b, t⟩
  cases b <;> split_ifs <;> simp_all

end
end commonware_verification_sake.formal
