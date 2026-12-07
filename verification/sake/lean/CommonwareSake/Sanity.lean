module
public import CommonwareSake.Steps

/-! # P1 and P4: what the last steps accept

Proves `dial_accepts_only` and `listen_accepts_only` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

/-- An honest identity verifies only the signature of its key over the transcript. -/
theorem verifies_identity {p : Std.U64} {transcript signature : Term}
    (h : verifies (.Identity (.Key p)) transcript signature = true) :
    signature = .Signature (.Key p) transcript := by
  cases signature <;> simp [verifies] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem signed_by_true {p : Std.U64} {m : Term} :
    formal.claims.terms.signed_by (.Signature (.Key p) m) p = RustM.ok true := by
  simp [formal.claims.terms.signed_by, eq_ok]

theorem signed_over_true {p : Std.U64} {m t : Term} (h : extendsB m t = true) :
    formal.claims.terms.signed_over (.Signature (.Key p) m) p t = RustM.ok true := by
  simp [formal.claims.terms.signed_over, eq_ok, extends_ok, h]

theorem signed_over_ok (s : Term) (p : Std.U64) (t : Term) : ∃ b, formal.claims.terms.signed_over s p t = RustM.ok b := by
  cases s <;> simp [formal.claims.terms.signed_over, eq_ok, extends_ok]

theorem claims_inside_ok (window : rules.Window) (time : Std.U64) :
    formal.claims.terms.inside window time = RustM.ok (decide (inside window time)) := by
  unfold formal.claims.terms.inside inside
  by_cases h1 : window.start.val ≤ time.val
  · by_cases h2 : time.val < window.end.val
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem dial_accepts_only_true (secret : Std.Usize) (transcript : Term) (listener : Std.U64)
    (window : rules.Window) (msg : rules.SynAck Term Term Term) :
    formal.claims.dial_accepts_only secret transcript listener window msg = RustM.ok true := by
  simp only [formal.claims.dial_accepts_only, formal.model.terms.identity, bind_ok, dial_end_eq,
    claims_inside_ok]
  unfold dialEnd
  by_cases hw : inside window msg.time_ms
  · by_cases hv : verifies (.Identity (.Key listener)) (dialSignedBack transcript msg) msg.sig = true
    · have hs := verifies_identity hv
      have hb : extendsB (dialSignedBack transcript msg) transcript = true :=
        extendsB_commit _ (extendsB_commit _ (extendsB_self _))
      rw [hs]
      simp [hw, signed_over_true hb]
      split_ifs <;> simp
    · obtain ⟨b, hb⟩ := signed_over_ok msg.sig listener transcript
      simp [hw, hv, hb]
  · simp [hw]

theorem listen_accepts_only_true (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (signer : Signer) (dialer : Std.U64) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_accepts_only early transcript now window signer dialer fresh msg =
      RustM.ok true := by
  simp only [formal.claims.listen_accepts_only, claims_inside_ok, formal.model.terms.identity,
    bind_ok, listen_start_eq]
  unfold listenStart
  by_cases hw : inside window msg.time_ms
  · by_cases hv : verifies (.Identity (.Key dialer))
        (listenOpening early transcript signer (.Identity (.Key dialer)) msg) msg.sig = true
    · have hs := verifies_identity hv
      have hv' := hv
      rw [hs] at hv' ⊢
      simp [hw, hv', signed_by_true]
    · simp [hw, hv]
  · simp [hw]

end
end commonware_verification_sake.formal
