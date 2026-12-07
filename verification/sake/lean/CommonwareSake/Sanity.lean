module
public import CommonwareSake.Completion

/-! # P1 and P4: what the last steps accept

Proves `dial_accepts_only` and `listen_accepts_only` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.hashed formal.model.trace formal.harness
@[expose] public section

variable {H D : Type _} {HI : formal.model.hashed.Hash H D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- An honest identity verifies only a signature of its key, over a term whose digest has the
bytes of the transcript's. -/
theorem hverifies_identity {law : Lawful HI A h} {p : Std.U64} {transcript signature : Term}
    (hv : hverifies law (.Identity (.Key p)) transcript signature = true) :
    ∃ m, signature = .Signature (.Key p) m ∧ viewF law m = viewF law transcript := by
  cases signature <;> simp [hverifies] at hv
  obtain ⟨rfl, hv⟩ := hv
  exact ⟨_, rfl, hv⟩

/-- `signed_by` as a function on terms. -/
def signedByB (s : Term) (p : Std.U64) : Bool :=
  match s with
  | .Signature k _ => decide (k = .Key p)
  | _ => false

theorem signed_by_eq (s : Term) (p : Std.U64) :
    formal.claims.terms.signed_by s p = RustM.ok (signedByB s p) := by
  cases s <;> simp [formal.claims.terms.signed_by, signedByB, eq_ok]

/-- `signed_over` as a function on terms. -/
def signedOverB (s : Term) (p : Std.U64) (t : Term) : Bool :=
  match s with
  | .Signature k m => decide (k = .Key p) && extendsB m t
  | _ => false

theorem signed_over_eq (s : Term) (p : Std.U64) (t : Term) :
    formal.claims.terms.signed_over s p t = RustM.ok (signedOverB s p t) := by
  cases s <;> simp [formal.claims.terms.signed_over, signedOverB, eq_ok, extends_ok]

/-- `signed_against` as a function on terms. -/
def signedAgainst (s t : Term) : Option formal.claims.terms.Collision :=
  match s with
  | .Signature _ m => some { a := m, b := t }
  | _ => none

theorem signed_against_eq (s t : Term) :
    signed_against s t = RustM.ok (signedAgainst s t) := by
  cases s <;> simp [signed_against, signedAgainst]

theorem dial_accepts_only_true (law : Lawful HI A h) (secret : Std.Usize) (transcript : Term)
    (listener : Std.U64) (window : rules.Window) (msg : rules.SynAck Term Term D) :
    formal.claims.dial_accepts_only HI A h secret transcript listener window msg =
      RustM.ok true := by
  simp only [formal.claims.dial_accepts_only, formal.model.terms.identity, bind_ok,
    hdial_end_eq law, claims_inside_ok, signed_by_eq, signed_over_eq, dial_checks_eq,
    signed_against_eq]
  unfold hDialEnd
  by_cases hw : inside window msg.time_ms
  · by_cases hv : hverifies law (.Identity (.Key listener)) (hDialSignedBack transcript msg)
        msg.sig = true
    · obtain ⟨m, hs, hview⟩ := hverifies_identity hv
      have hb : extendsB (hDialSignedBack transcript msg) transcript = true :=
        extendsB_commit _ (extendsB_commit _ (extendsB_self _))
      rw [hs] at hv ⊢
      by_cases he : extendsB m transcript = true
      · simp [hw, hv, he, signedByB, signedOverB]
        split_ifs <;> simp
      · have hne : m ≠ hDialSignedBack transcript msg := by
          rintro rfl; exact he hb
        simp [hw, hv, he, signedByB, signedOverB, signedAgainst, is_collision_eq law, hne, hview]
        split_ifs <;> simp
    · cases hsig : msg.sig <;> simp [hw, hsig, signedByB, signedOverB, signedAgainst] at hv ⊢ <;>
        split_ifs <;> simp_all [is_collision_eq law]
  · simp [hw]

theorem listen_accepts_only_true (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (signer : Signer) (dialer : Std.U64)
    (fresh : Std.Usize) (msg : rules.Syn Term Term) :
    formal.claims.listen_accepts_only HI A h early transcript now window signer dialer fresh msg =
      RustM.ok true := by
  simp only [formal.claims.listen_accepts_only, claims_inside_ok, formal.model.terms.identity,
    bind_ok, hlisten_start_eq law, signed_by_eq]
  unfold hListenStart
  by_cases hw : inside window msg.time_ms
  · by_cases hv : hverifies law (.Identity (.Key dialer))
        (listenOpening early transcript signer (.Identity (.Key dialer)) msg) msg.sig = true
    · obtain ⟨m, hs, _⟩ := hverifies_identity hv
      rw [hs] at hv ⊢
      by_cases hl : lowOrder msg.epk <;> simp [hw, hv, hl, signedByB]
    · simp [hw, hv]
  · simp [hw]

end
end commonware_verification_sake.formal
