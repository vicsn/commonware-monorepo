module
public import CommonwareSake.Steps

/-! # P2: a listener draws its ephemeral secret only after the dialer's signature verifies

Proves `listen_draws_after_verifying` of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

theorem listen_draws_after_verifying_true (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (signer : Signer) (peer : Term) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_draws_after_verifying early transcript now window signer peer fresh
      msg = RustM.ok true := by
  simp only [formal.claims.listen_draws_after_verifying, formal.harness.listen_rejects_syn,
    clone_ok, bind_ok, listen_start_eq, formal.harness.rejects_syn,
    listen_start_unavailable]
  unfold listenStart
  split_ifs <;> simp_all

end
end commonware_verification_sake.formal
