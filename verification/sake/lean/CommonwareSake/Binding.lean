module
public import CommonwareSake.Hashed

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

theorem dialer_signature_eq (ns : Std.U64) (early : Bool) (now : Std.U64) (dialer : Std.U64)
    (listener : Term) (secret : Std.Usize) :
    formal.environment.harness.dialer_signature HI A h ns early now dialer listener secret =
      RustM.ok (.Signature (.Key dialer) (dialSigned early (start ns early) now dialer listener
        secret)) := by
  simp [formal.environment.harness.dialer_signature, start_ok, hdial_start_eq]

theorem dialSigned_inj {ns ns' now now' : Std.U64} {early early' : Bool} {dialer : Std.U64}
    {listener listener' : Term} {secret secret' : Std.Usize}
    (e : dialSigned early (start ns early) now dialer listener secret =
      dialSigned early' (start ns' early') now' dialer listener' secret') :
    ns = ns' ∧ early = early' ∧ now = now' ∧ listener = listener' ∧ secret = secret' := by
  cases early <;> cases early' <;> simp [dialSigned, start] at e <;> simp [e]

theorem dialer_signature_binds_true (law : Lawful HI A h) (input : formal.claims.inputs.DialerSignatureBinds) :
    formal.claims.dialer_signature_binds HI A h input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, dialer, listener, secret⟩, ⟨ns', early', now', dialer', listener', secret'⟩⟩ := input
  simp only [formal.claims.dialer_signature_binds, dialer_signature_eq, bind_ok, alike_eq law]
  by_cases hal : dialer = dialer' ∧
      viewF law (dialSigned early (start ns early) now dialer listener secret) =
        viewF law (dialSigned early' (start ns' early') now' dialer' listener' secret')
  · obtain ⟨rfl, hv⟩ := hal
    by_cases hall : ns = ns' ∧ early = early' ∧ now = now' ∧ listener = listener' ∧
        secret = secret'
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hall
      simp
    · have hne : dialSigned early (start ns early) now dialer listener secret ≠
          dialSigned early' (start ns' early') now' dialer listener' secret' :=
        fun e => hall (dialSigned_inj e)
      simp [alikeB, hv, signed_both_sig, is_collision_eq law, hne]
  · simp only [alikeB, Term.Key.injEq]
    simp [hal]

theorem listener_signature_eq (law : Lawful HI A h) (ns : Std.U64) (early : Bool)
    (now : Std.U64) (window : rules.Window) (listener : Std.U64) (dialer : Term)
    (secret : Std.Usize) (msg : rules.Syn Term Term) :
    formal.environment.harness.listener_signature HI A h ns early now window listener dialer secret msg =
      RustM.ok (if inside window msg.time_ms ∧
          hverifies law dialer (listenOpening early (start ns early) listener dialer msg) msg.sig ∧
          lowOrder msg.epk = false
        then
        .some (.Signature (.Key listener)
          (listenSigned early (start ns early) now listener dialer secret msg))
        else .none) := by
  simp only [formal.environment.harness.listener_signature, start_ok, clone_ok, hlisten_start_eq law, bind_ok,
    hListenStart]
  by_cases hw : inside window msg.time_ms <;>
    by_cases hv : hverifies law dialer (listenOpening early (start ns early) listener dialer msg)
      msg.sig = true <;> by_cases hl : lowOrder msg.epk <;> simp [hw, hv, hl]

theorem listenSigned_inj {ns ns' now now' : Std.U64} {early early' : Bool} {listener : Std.U64}
    {dialer dialer' : Term} {secret secret' : Std.Usize} {msg msg' : rules.Syn Term Term}
    (e : listenSigned early (start ns early) now listener dialer secret msg =
      listenSigned early' (start ns' early') now' listener dialer' secret' msg') :
    ns = ns' ∧ early = early' ∧ now = now' ∧ dialer = dialer' ∧ secret = secret' ∧
      msg.time_ms = msg'.time_ms ∧ msg.epk = msg'.epk := by
  cases early <;> cases early' <;> simp [listenSigned, listenOpening, start] at e <;> simp [e]

theorem listener_signature_binds_true (law : Lawful HI A h) (input : formal.claims.inputs.ListenerSignatureBinds) :
    formal.claims.listener_signature_binds HI A h input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, window, listener, dialer, secret, msg⟩, ⟨ns', early', now', window', listener', dialer', secret', msg'⟩⟩ := input
  simp only [formal.claims.listener_signature_binds, terms_copy_ok, listener_signature_eq law, bind_ok]
  by_cases c1 : inside window msg.time_ms ∧
      hverifies law dialer (listenOpening early (start ns early) listener dialer msg) msg.sig
        = true ∧ lowOrder msg.epk = false
  · by_cases c2 : inside window' msg'.time_ms ∧
        hverifies law dialer' (listenOpening early' (start ns' early') listener' dialer' msg')
          msg'.sig = true ∧ lowOrder msg'.epk = false
    · simp only [c1, c2, and_self, ↓reduceIte, alike_eq law, bind_ok]
      by_cases hal : listener = listener' ∧
          viewF law (listenSigned early (start ns early) now listener dialer secret msg) =
            viewF law (listenSigned early' (start ns' early') now' listener' dialer' secret' msg')
      · obtain ⟨rfl, hv⟩ := hal
        by_cases hall : ns = ns' ∧ early = early' ∧ now = now' ∧ dialer = dialer' ∧
            secret = secret' ∧ msg.time_ms = msg'.time_ms ∧ msg.epk = msg'.epk
        · obtain ⟨rfl, rfl, rfl, rfl, rfl, ht, he⟩ := hall
          simp [ht, he]
        · have hne : listenSigned early (start ns early) now listener dialer secret msg ≠
              listenSigned early' (start ns' early') now' listener dialer' secret' msg' :=
            fun e => hall (listenSigned_inj e)
          simp [alikeB, hv, signed_both_sig, is_collision_eq law, hne]
      · simp only [alikeB, Term.Key.injEq]
        simp [hal]
    · simp only [c1, c2, and_self, ↓reduceIte]
  · simp only [c1, ↓reduceIte]

theorem roles_sign_different_transcripts_true (law : Lawful HI A h) (input : formal.claims.inputs.RolesSignDifferentTranscripts) :
    formal.claims.roles_sign_different_transcripts HI A h input = RustM.ok true := by
  obtain ⟨⟨ns, early, now, dialer, listener, secret⟩, ⟨ns', early', now', window, listener', dialer', secret', msg⟩⟩ := input
  simp only [formal.claims.roles_sign_different_transcripts, terms_copy_ok, listener_signature_eq law,
    dialer_signature_eq, bind_ok]
  split_ifs
  · have hne : dialSigned early (start ns early) now dialer listener secret ≠
        listenSigned early' (start ns' early') now' listener' dialer' secret' msg := by
      cases early <;> cases early' <;> simp [listenSigned, listenOpening, dialSigned, start]
    simp only [alike_eq law, bind_ok, alikeB, signed_both_sig, is_collision_eq law]
    by_cases hv : dialer = listener' ∧
        viewF law (dialSigned early (start ns early) now dialer listener secret) =
          viewF law (listenSigned early' (start ns' early') now' listener' dialer' secret' msg)
    · obtain ⟨rfl, hv⟩ := hv
      simp [hv, hne]
    · simp only [Term.Key.injEq]
      simp [hv]
  · rfl

end
end commonware_verification_sake.formal
