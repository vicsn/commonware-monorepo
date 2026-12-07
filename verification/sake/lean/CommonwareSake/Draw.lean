module
public import CommonwareSake.Hashed

/-! # P2: a listener draws its ephemeral secret only after the dialer's signature verifies

Proves `listen_draws_after_verifying` of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.hashed formal.model.trace formal.harness
@[expose] public section

variable {H D : Type _} {HI : formal.model.hashed.Hash H D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

theorem listen_draws_after_verifying_true (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (signer : Signer) (peer : Term) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_draws_after_verifying HI A h early transcript now window signer peer
      fresh msg = RustM.ok true := by
  simp only [formal.claims.listen_draws_after_verifying, formal.harness.listen_rejects_syn,
    clone_ok, bind_ok, hlisten_start_eq law, formal.harness.rejects_syn,
    hlisten_start_unavailable law]
  unfold hListenStart
  split_ifs <;> simp_all

end
end commonware_verification_sake.formal
