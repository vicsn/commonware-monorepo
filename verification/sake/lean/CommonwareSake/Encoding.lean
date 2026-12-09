module
public import CommonwareSake.Sanity

/-! # Keys of small order and re-encoded keys

Proves `steps_reject_low_order` and `listener_rejects_reencoded_key` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- The class of a key under `equivalent`. -/
def cls (t : Term) : Term :=
  match t with
  | .Ephemeral n _ => .Ephemeral n 0#u64
  | .LowOrder _ => .LowOrder 0#u64
  | _ => t

theorem equivalent_eq (a b : Term) :
    formal.environment.model.symbolic.equivalent a b = RustM.ok (decide (cls a = cls b)) := by
  cases a <;> cases b <;> simp [formal.environment.model.symbolic.equivalent, cls]

theorem low_order_eq (t : Term) : formal.claims.terms.low_order t = RustM.ok (lowOrder t) := by
  cases t <;> simp [formal.claims.terms.low_order, lowOrder]

theorem steps_reject_low_order_true (law : Lawful HI A h) (input : (formal.claims.inputs.StepsRejectLowOrder D)) :
    formal.claims.steps_reject_low_order HI A h input = RustM.ok true := by
  obtain ⟨⟨early, transcript, now, window, signer, fresh⟩, peer, syn, secret, kept, synAck⟩ := input
  simp only [formal.claims.steps_reject_low_order, clone_ok, terms_copy_ok, bind_ok,
    hlisten_start_eq law, hdial_end_eq law, hListenStart, hDialEnd, low_order_eq, accepts]
  split_ifs <;> simp_all

theorem listener_rejects_reencoded_key_true (law : Lawful HI A h) (input : formal.claims.inputs.ListenerRejectsReencodedKey) :
    formal.claims.listener_rejects_reencoded_key HI A h input = RustM.ok true := by
  obtain ⟨⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩, epk⟩ := input
  cases epk with
  | Ephemeral n r =>
    by_cases hn : n = dialerSecret
    · subst hn
      by_cases hr : r = 0#u64
      · subst hr
        simp [formal.claims.listener_rejects_reencoded_key, formal.environment.model.symbolic.start,
          formal.environment.model.symbolic.identity, hdial_start_eq, equivalent_eq]
      · cases early <;>
          simp [formal.claims.listener_rejects_reencoded_key, formal.environment.model.symbolic.start,
            formal.environment.model.symbolic.identity, hdial_start_eq, equivalent_eq, cls, hr, lowOrder,
            listen_checks_eq, hlisten_start_eq law, hListenStart, is_collision_eq law,
            hverifies, dialSigned, listenOpening] <;>
          split_ifs <;> simp_all
    · simp [formal.claims.listener_rejects_reencoded_key, formal.environment.model.symbolic.start,
        formal.environment.model.symbolic.identity, hdial_start_eq, equivalent_eq, cls, hn]
  | _ =>
    simp [formal.claims.listener_rejects_reencoded_key, formal.environment.model.symbolic.start,
      formal.environment.model.symbolic.identity, hdial_start_eq, equivalent_eq, cls]

end
end commonware_verification_sake.formal
