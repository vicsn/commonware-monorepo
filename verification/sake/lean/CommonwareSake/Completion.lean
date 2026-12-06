module
public import CommonwareSake.Steps

/-! # P3: honest runs complete

Proves `handshake_completes` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

/-- Two fresh values share one secret, whichever computes it. -/
theorem dh_comm (a b : Std.Usize) : dh a (.Ephemeral b) = dh b (.Ephemeral a) := by
  simp only [dh]
  by_cases h1 : a.val ≤ b.val <;> by_cases h2 : b.val ≤ a.val
  · have : a = b := UScalar.eq_of_val_eq (by omega)
    subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

theorem handshake_completes_true (ns : Std.U64) (early : Bool) (dialer listener : Std.U64)
    (dialerNow : Std.U64) (dialerWindow : rules.Window) (dialerSecret : Std.Usize)
    (listenerNow : Std.U64) (listenerWindow : rules.Window) (listenerSecret : Std.Usize) :
    formal.claims.handshake_completes ns early dialer listener dialerNow dialerWindow
      dialerSecret listenerNow listenerWindow listenerSecret = RustM.ok true := by
  have ins : ∀ (w : rules.Window) (t : Std.U64),
      formal.claims.terms.inside w t = RustM.ok (decide (inside w t)) := by
    intro w t
    unfold formal.claims.terms.inside inside
    by_cases h1 : w.start.val ≤ t.val <;> by_cases h2 : t.val < w.end.val <;>
      simp [h1, h2]
  by_cases hl : inside listenerWindow dialerNow
  · by_cases hd : inside dialerWindow listenerNow
    · simp [formal.claims.handshake_completes, ins, hl, hd, formal.claims.terms.copy,
        formal.model.terms.start, formal.model.terms.identity, dial_start_eq, listen_start_eq, listenStart,
        dial_end_eq, dialEnd, listen_end_eq, listenEnd]
      cases early <;>
        simp [verifies, listenOpening, dialSigned, dialSignedBack, dialKept, listenSigned,
          listenSecret, dialSecret, dh_comm, hd]
    · simp [formal.claims.handshake_completes, ins, hl, hd]
  · simp [formal.claims.handshake_completes, ins, hl]

end
end commonware_verification_sake.formal
