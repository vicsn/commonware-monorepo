module
public import CommonwareSake.Hashed

/-! # Honest runs complete

Proves `handshake_completes` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- Two fresh values share one secret, whichever computes it. -/
theorem dh_comm (a b : Std.Usize) (r : Std.U64) :
    dh a (.Ephemeral b r) = dh b (.Ephemeral a r) := by
  simp only [dh]
  by_cases h1 : a.val ≤ b.val <;> by_cases h2 : b.val ≤ a.val
  · have : a = b := UScalar.eq_of_val_eq (by omega)
    subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

theorem claims_inside_ok (window : rules.Window) (time : Std.U64) :
    formal.claims.terms.inside window time = RustM.ok (decide (inside window time)) := by
  unfold formal.claims.terms.inside inside
  by_cases h1 : window.start.val ≤ time.val <;> by_cases h2 : time.val < window.end.val <;>
    simp [h1, h2]

theorem handshake_completes_true (law : Lawful HI A h) (input : formal.claims.inputs.Handshake) :
    formal.claims.handshake_completes HI A h input = RustM.ok true := by
  obtain ⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩ := input
  by_cases hl : inside listenerWindow dialerNow
  · by_cases hd : inside dialerWindow listenerNow
    · simp [formal.claims.handshake_completes, claims_inside_ok, hl, hd, formal.claims.terms.copy,
        formal.environment.model.symbolic.start, formal.environment.model.symbolic.identity, hdial_start_eq,
        hlisten_start_eq law, hListenStart, hdial_end_eq law, hDialEnd, hlisten_end_eq law,
        hListenEnd]
      cases early <;>
        simp [hverifies, listenOpening, dialSigned, hDialSignedBack, dialKept, listenSigned,
          listenSecret, hDialSecret, dh_comm, hd, lowOrder]
    · simp [formal.claims.handshake_completes, claims_inside_ok, hl, hd]
  · simp [formal.claims.handshake_completes, claims_inside_ok, hl]

end
end commonware_verification_sake.formal
