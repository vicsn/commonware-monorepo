module
public import CommonwareSake.Kex

/-! # Signatures bind what the handshake agrees on, and the two roles sign different transcripts

Proves `dialer_signature_binds`, `listener_signature_binds` and
`roles_sign_different_transcripts` of `cryptography/src/handshake/sake/formal/claims.rs`: two
signatures that a verifier cannot tell apart sign the same transcript, or the two transcripts are a
collision of the hash. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : rules.Exchange K Term Term Std.Usize} {k : K}

/-- The `Syn` of a dialer under the key exchange. -/
theorem dialer_syn_eq (kl : KLawful KI k) (ns : Std.U64) (early : Bool) (now : Std.U64)
    (dialer : Std.U64) (listener : Term) (secret : Std.Usize) :
    formal.environment.harness.dialer_syn HI KI A h k ⟨ns, early, now, dialer, listener, secret⟩ =
      RustM.ok (⟨now, pubF kl secret, .Signature (.Key dialer)
        (dialSignedK early (start ns early) now dialer listener (pubF kl secret))⟩ :
          rules.Syn Term Term) := by
  simp [formal.environment.harness.dialer_syn, start_ok, clone_ok, kdial_start_eq kl]

theorem dialSignedK_inj {ns ns' now now' : Std.U64} {early early' : Bool} {dialer : Std.U64}
    {listener listener' e e' : Term}
    (h : dialSignedK early (start ns early) now dialer listener e =
      dialSignedK early' (start ns' early') now' dialer listener' e') :
    ns = ns' ∧ early = early' ∧ now = now' ∧ listener = listener' ∧ e = e' := by
  cases early <;> cases early' <;> simp [dialSignedK, start] at h <;> simp [h]

theorem dialer_signature_binds_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.DialerSignatureBinds) :
    formal.claims.dialer_signature_binds HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, dialer, listener, secret⟩, ⟨ns', early', now', dialer', listener', secret'⟩⟩ := input
  simp only [formal.claims.dialer_signature_binds, dialer_syn_eq kl, bind_ok, alike_eq law]
  by_cases hal : dialer = dialer' ∧
      viewF law (dialSignedK early (start ns early) now dialer listener (pubF kl secret)) =
        viewF law (dialSignedK early' (start ns' early') now' dialer' listener' (pubF kl secret'))
  · obtain ⟨rfl, hv⟩ := hal
    by_cases hall : ns = ns' ∧ early = early' ∧ now = now' ∧ listener = listener' ∧
        pubF kl secret = pubF kl secret'
    · obtain ⟨rfl, rfl, rfl, rfl, he⟩ := hall
      simp [he]
    · have hne : dialSignedK early (start ns early) now dialer listener (pubF kl secret) ≠
          dialSignedK early' (start ns' early') now' dialer listener' (pubF kl secret') :=
        fun e => hall (dialSignedK_inj e)
      simp only [alikeB, hv, and_self, decide_true, ↓reduceIte]
      split_ifs <;> simp_all [signed_both_sig, is_collision_eq law]
  · simp only [alikeB, Term.Key.injEq]
    simp [hal]

/-- The `SynAck` of a listener under the key exchange, if it answers. -/
theorem listener_syn_ack_eq (law : Lawful HI A h) (kl : KLawful KI k) (ns : Std.U64) (early : Bool)
    (now : Std.U64) (window : rules.Window) (listener : Std.U64) (dialer : Term)
    (secret : Std.Usize) (msg : rules.Syn Term Term) :
    formal.environment.harness.listener_syn_ack HI KI A h k
        ⟨ns, early, now, window, listener, dialer, secret, msg⟩ =
      RustM.ok (match kListenStart law kl early (start ns early) now window listener dialer secret
          msg with
        | .Ok (_, a) => some a
        | .Err _ => none) := by
  simp only [formal.environment.harness.listener_syn_ack, start_ok, clone_ok, klisten_start_eq law kl,
    bind_ok]
  rcases kListenStart law kl early (start ns early) now window listener dialer secret msg with
    ⟨t, a⟩ | r <;> rfl

theorem listenSignedK_inj {ns ns' now now' : Std.U64} {early early' : Bool} {listener : Std.U64}
    {dialer dialer' e e' : Term} {msg msg' : rules.Syn Term Term}
    (h : listenSignedK early (start ns early) now listener dialer e msg =
      listenSignedK early' (start ns' early') now' listener dialer' e' msg') :
    ns = ns' ∧ early = early' ∧ now = now' ∧ dialer = dialer' ∧ e = e' ∧
      msg.time_ms = msg'.time_ms ∧ msg.epk = msg'.epk := by
  cases early <;> cases early' <;> simp [listenSignedK, listenOpening, start] at h <;> simp [h]

/-- A listener that answers signs its transcript with its key and sends its ephemeral key. -/
theorem kListenStart_ok {law : Lawful HI A h} {kl : KLawful KI k} {early : Bool} {transcript : Term}
    {now : Std.U64} {window : rules.Window} {listener : Signer} {dialer : Term}
    {secret : Std.Usize} {msg : rules.Syn Term Term} {t : Term} {a : rules.SynAck Term Term D}
    (h : kListenStart law kl early transcript now window listener dialer secret msg = .Ok (t, a)) :
    a.epk = pubF kl secret ∧
      a.sig = .Signature (.Key listener)
        (listenSignedK early transcript now listener dialer (pubF kl secret) msg) := by
  unfold kListenStart at h
  split_ifs at h
  simp at h
  split_ifs at h
  simp at h
  rw [← h.2]
  exact ⟨rfl, rfl⟩

theorem listener_signature_binds_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.ListenerSignatureBinds) :
    formal.claims.listener_signature_binds HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, window, listener, dialer, secret, msg⟩, ⟨ns', early', now', window', listener', dialer', secret', msg'⟩⟩ := input
  simp only [formal.claims.listener_signature_binds, listener_syn_ack_eq law kl, bind_ok]
  rcases h1 : kListenStart law kl early (start ns early) now window listener dialer secret msg
    with ⟨t, a⟩ | r
  · rcases h2 : kListenStart law kl early' (start ns' early') now' window' listener' dialer' secret'
      msg' with ⟨t', a'⟩ | r'
    · obtain ⟨he, hs⟩ := kListenStart_ok h1
      obtain ⟨he', hs'⟩ := kListenStart_ok h2
      simp only [alike_eq law, bind_ok, hs, hs', he, he']
      by_cases hal : listener = listener' ∧
          viewF law (listenSignedK early (start ns early) now listener dialer (pubF kl secret) msg) =
            viewF law (listenSignedK early' (start ns' early') now' listener' dialer'
              (pubF kl secret') msg')
      · obtain ⟨rfl, hv⟩ := hal
        by_cases hall : ns = ns' ∧ early = early' ∧ now = now' ∧ dialer = dialer' ∧
            pubF kl secret = pubF kl secret' ∧ msg.time_ms = msg'.time_ms ∧ msg.epk = msg'.epk
        · obtain ⟨rfl, rfl, rfl, rfl, he, ht, hm⟩ := hall
          simp [he, ht, hm]
        · have hne : listenSignedK early (start ns early) now listener dialer (pubF kl secret) msg ≠
              listenSignedK early' (start ns' early') now' listener dialer' (pubF kl secret') msg' :=
            fun e => hall (listenSignedK_inj e)
          simp only [alikeB, hv, and_self, decide_true, ↓reduceIte]
          split_ifs <;> simp_all [signed_both_sig, is_collision_eq law]
      · simp only [alikeB, Term.Key.injEq]
        simp [hal]
    · rfl
  · rfl

theorem roles_sign_different_transcripts_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.RolesSignDifferentTranscripts) :
    formal.claims.roles_sign_different_transcripts HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, dialer, listener, secret⟩, ⟨ns', early', now', window, listener', dialer', secret', msg⟩⟩ := input
  simp only [formal.claims.roles_sign_different_transcripts, listener_syn_ack_eq law kl,
    dialer_syn_eq kl, bind_ok]
  rcases h1 : kListenStart law kl early' (start ns' early') now' window listener' dialer' secret' msg
    with ⟨t, a⟩ | r
  · obtain ⟨-, hs⟩ := kListenStart_ok h1
    have hne : dialSignedK early (start ns early) now dialer listener (pubF kl secret) ≠
        listenSignedK early' (start ns' early') now' listener' dialer' (pubF kl secret') msg := by
      cases early <;> cases early' <;> simp [listenSignedK, listenOpening, dialSignedK, start]
    simp only [alike_eq law, bind_ok, alikeB, hs, signed_both_sig, is_collision_eq law]
    by_cases hv : dialer = listener' ∧
        viewF law (dialSignedK early (start ns early) now dialer listener (pubF kl secret)) =
          viewF law (listenSignedK early' (start ns' early') now' listener' dialer'
            (pubF kl secret') msg)
    · obtain ⟨rfl, hv⟩ := hv
      simp [hv, hne]
    · simp only [Term.Key.injEq]
      simp [hv]
  · rfl

end
end commonware_verification_sake.formal
