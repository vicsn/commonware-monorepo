module
public import CommonwareSake.Completion
public import CommonwareSake.Kex

/-! # What the last steps accept

Proves `dial_accepts_only` and `listen_accepts_only` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : rules.Exchange K Term Term Std.Usize} {k : K}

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
def signedAgainst (s t : Term) : Option (formal_hash.Collision Term) :=
  match s with
  | .Signature _ m => some { a := m, b := t }
  | _ => none

theorem signed_against_eq (s t : Term) :
    signed_against s t = RustM.ok (signedAgainst s t) := by
  cases s <;> simp [signed_against, signedAgainst]

theorem dial_accepts_only_true (law : Lawful HI A h) (kl : KLawful KI k) (input : (formal.claims.inputs.DialAcceptsOnly D)) :
    formal.claims.dial_accepts_only HI KI A h k input = RustM.ok true := by
  obtain ⟨secret, transcript, listener, window, msg⟩ := input
  simp only [formal.claims.dial_accepts_only, formal.environment.model.symbolic.identity, bind_ok, clone_ok,
    kdial_end_eq law kl, claims_inside_ok, signed_by_eq, signed_over_eq, dial_checks_eq,
    signed_against_eq]
  unfold kDialEnd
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

theorem listen_accepts_only_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.ListenAcceptsOnly) :
    formal.claims.listen_accepts_only HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨early, transcript, now, window, signer, fresh⟩, dialer, msg⟩ := input
  simp only [formal.claims.listen_accepts_only, clone_ok, claims_inside_ok, formal.environment.model.symbolic.identity,
    bind_ok, klisten_start_eq law kl, signed_by_eq]
  unfold kListenStart
  by_cases hw : inside window msg.time_ms
  · by_cases hv : hverifies law (.Identity (.Key dialer))
        (listenOpening early transcript signer (.Identity (.Key dialer)) msg) msg.sig = true
    · obtain ⟨m, hs, _⟩ := hverifies_identity hv
      rw [hs] at hv ⊢
      split <;> simp_all [signedByB]
    · simp [hw, hv]
  · simp [hw]

end
end commonware_verification_sake.formal
