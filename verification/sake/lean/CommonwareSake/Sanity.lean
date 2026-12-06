module
public import CommonwareSake.Steps

/-! # P4: the steps reject signatures of other identities and a reflected confirmation

Proves `dial_accepts_only_listener`, `listen_accepts_only_dialer`,
`listen_rejects_own_confirmation` and `dial_rejects_other_transcript` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

/-- An honest identity verifies only signatures made with its key. -/
theorem verifies_identity {p : Std.U64} {transcript signature : Term}
    (h : verifies (.Identity (.Key p)) transcript signature = true) :
    ∃ m, signature = .Signature (.Key p) m := by
  cases signature <;> simp [verifies] at h
  exact ⟨_, by rw [h.1]⟩

/-- `signed_by` is false unless the signature is by the participant's key. -/
theorem signed_by_false {sig : Term} {p : Std.U64}
    (h : ∀ m, sig ≠ .Signature (.Key p) m) : formal.claims.terms.signed_by sig p = RustM.ok false := by
  cases sig with
  | Signature k m =>
    simp only [formal.claims.terms.signed_by, eq_ok]
    have : k ≠ .Key p := fun hk => h m (by rw [hk])
    simp [this]
  | _ => simp [formal.claims.terms.signed_by]

theorem signed_by_true {p : Std.U64} {m : Term} :
    formal.claims.terms.signed_by (.Signature (.Key p) m) p = RustM.ok true := by
  simp [formal.claims.terms.signed_by, eq_ok]

theorem dial_accepts_only_listener_true (secret : Std.Usize) (transcript : Term) (listener : Std.U64)
    (window : rules.Window) (msg : rules.SynAck Term Term Term) :
    formal.claims.dial_accepts_only_listener secret transcript listener window msg =
      RustM.ok true := by
  by_cases other : ∃ m, msg.sig = .Signature (.Key listener) m
  · obtain ⟨m, hm⟩ := other
    simp [formal.claims.dial_accepts_only_listener, hm, signed_by_true]
  · push Not at other
    simp only [formal.claims.dial_accepts_only_listener, signed_by_false other, bind_ok,
      formal.model.terms.identity, dial_end_eq, dialEnd]
    split_ifs <;> try simp
    all_goals
      obtain ⟨m, hm⟩ := verifies_identity (by assumption)
      exact absurd hm (other m)

theorem listen_accepts_only_dialer_true (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (signer : Signer) (dialer : Std.U64) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_accepts_only_dialer early transcript now window signer dialer fresh
      msg = RustM.ok true := by
  by_cases other : ∃ m, msg.sig = .Signature (.Key dialer) m
  · obtain ⟨m, hm⟩ := other
    simp [formal.claims.listen_accepts_only_dialer, hm, signed_by_true]
  · push Not at other
    simp only [formal.claims.listen_accepts_only_dialer, signed_by_false other, bind_ok,
      formal.model.terms.identity, listen_start_eq, listenStart]
    split_ifs <;> try simp
    all_goals
      obtain ⟨m, hm⟩ := verifies_identity (by assumption)
      exact absurd hm (other m)

/-- The two labels give different codes. -/
theorem tags_ne : listenerTag ≠ dialerTag := by
  simp [listenerTag, dialerTag]

theorem listen_rejects_own_confirmation_true (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (signer : Signer) (peer : Term) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_rejects_own_confirmation early transcript now window signer peer fresh
      msg = RustM.ok true := by
  simp only [formal.claims.listen_rejects_own_confirmation, listen_start_eq, bind_ok, listenStart]
  split_ifs <;> simp [listen_end_eq, listenEnd]

theorem dial_rejects_other_transcript_true (secret : Std.Usize) (transcript : Term)
    (listener : Std.U64) (window : rules.Window) (time_ms : Std.U64)
    (epk signed confirmation : Term) :
    formal.claims.dial_rejects_other_transcript secret transcript listener window time_ms epk
      signed confirmation = RustM.ok true := by
  by_cases pre : extendsB signed transcript = true
  · simp [formal.claims.dial_rejects_other_transcript, extends_ok, pre]
  · simp only [formal.claims.dial_rejects_other_transcript, extends_ok, Bool.not_eq_true] at *
    simp only [pre, bind_ok, formal.model.terms.identity, dial_end_eq, dialEnd]
    split_ifs <;> try simp
    all_goals
      rename_i h2 _
      simp only [verifies, dialSignedBack, decide_eq_true_eq] at h2
      rw [h2.2, extendsB_commit _ (extendsB_commit _ (extendsB_self _))] at pre
      simp at pre

end
end commonware_verification_sake.formal
