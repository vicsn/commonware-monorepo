module
public import CommonwareSake.Sanity

/-! # P14: keys of small order and re-encoded keys

Proves `steps_reject_low_order` and `listener_rejects_reencoded_key` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.hashed formal.model.trace formal.harness
@[expose] public section

variable {H D : Type _} {HI : formal.model.hashed.Hash H D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- The class of a key under `equivalent`. -/
def cls (t : Term) : Term :=
  match t with
  | .Ephemeral n _ => .Ephemeral n 0#u64
  | .LowOrder _ => .LowOrder 0#u64
  | _ => t

theorem equivalent_eq (a b : Term) :
    formal.model.terms.equivalent a b = RustM.ok (decide (cls a = cls b)) := by
  cases a <;> cases b <;> simp [formal.model.terms.equivalent, cls]

theorem low_order_eq (t : Term) : formal.claims.terms.low_order t = RustM.ok (lowOrder t) := by
  cases t <;> simp [formal.claims.terms.low_order, lowOrder]

theorem steps_reject_low_order_true (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (signer : Signer) (peer : Term) (fresh : Std.Usize)
    (syn : rules.Syn Term Term) (secret : Std.Usize) (kept : Term)
    (synAck : rules.SynAck Term Term D) :
    formal.claims.steps_reject_low_order HI A h early transcript now window signer peer fresh syn
      secret kept synAck = RustM.ok true := by
  simp only [formal.claims.steps_reject_low_order, clone_ok, formal.claims.terms.copy, bind_ok,
    hlisten_start_eq law, hdial_end_eq law, hListenStart, hDialEnd, low_order_eq, accepts]
  split_ifs <;> simp_all

theorem listener_rejects_reencoded_key_true (law : Lawful HI A h) (ns : Std.U64) (early : Bool)
    (dialer listener : Std.U64) (dialerNow : Std.U64) (dialerSecret : Std.Usize) (epk : Term)
    (listenerNow : Std.U64) (listenerWindow : rules.Window) (listenerSecret : Std.Usize) :
    formal.claims.listener_rejects_reencoded_key HI A h ns early dialer listener dialerNow
      dialerSecret epk listenerNow listenerWindow listenerSecret = RustM.ok true := by
  cases epk with
  | Ephemeral n r =>
    by_cases hn : n = dialerSecret
    · subst hn
      by_cases hr : r = 0#u64
      · subst hr
        simp [formal.claims.listener_rejects_reencoded_key, formal.model.terms.start,
          formal.model.terms.identity, hdial_start_eq, equivalent_eq]
      · cases early <;>
          simp [formal.claims.listener_rejects_reencoded_key, formal.model.terms.start,
            formal.model.terms.identity, hdial_start_eq, equivalent_eq, cls, hr, lowOrder,
            listen_checks_eq, hlisten_start_eq law, hListenStart, is_collision_eq law,
            hverifies, dialSigned, listenOpening] <;>
          split_ifs <;> simp_all
    · simp [formal.claims.listener_rejects_reencoded_key, formal.model.terms.start,
        formal.model.terms.identity, hdial_start_eq, equivalent_eq, cls, hn]
  | _ =>
    simp [formal.claims.listener_rejects_reencoded_key, formal.model.terms.start,
      formal.model.terms.identity, hdial_start_eq, equivalent_eq, cls]

end
end commonware_verification_sake.formal
