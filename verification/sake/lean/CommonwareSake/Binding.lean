module
public import CommonwareSake.Steps

/-! # P5: signatures bind what the handshake agrees on, and the two roles sign different transcripts

Proves `dialer_signature_binds`, `listener_signature_binds` and `roles_sign_different_transcripts`
of `cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

theorem dialer_signature_eq (ns : Std.U64) (early : Bool) (now : Std.U64) (dialer : Std.U64)
    (listener : Term) (secret : Std.Usize) :
    formal.harness.dialer_signature ns early now dialer listener secret =
      RustM.ok (.Signature (.Key dialer) (dialSigned early (start ns early) now dialer listener
        secret)) := by
  simp [formal.harness.dialer_signature, start_ok, dial_start_eq]

theorem dialer_signature_binds_true (ns : Std.U64) (early : Bool) (now : Std.U64) (dialer : Std.U64)
    (listener : Term) (secret : Std.Usize) (ns' : Std.U64) (early' : Bool) (now' : Std.U64)
    (dialer' : Std.U64) (listener' : Term) (secret' : Std.Usize) :
    formal.claims.dialer_signature_binds ns early now dialer listener secret ns' early' now'
      dialer' listener' secret' = RustM.ok true := by
  simp only [formal.claims.dialer_signature_binds, dialer_signature_eq, bind_ok]
  by_cases h : Term.Signature (.Key dialer) (dialSigned early (start ns early) now dialer listener
      secret) =
    .Signature (.Key dialer') (dialSigned early' (start ns' early') now' dialer' listener' secret')
  · simp only [Term.Signature.injEq, Term.Key.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases early <;> cases early' <;> simp [dialSigned, start] at h <;> simp [h]
  · simp [h]

theorem listener_signature_eq (ns : Std.U64) (early : Bool) (now : Std.U64)
    (window : rules.Window) (listener : Std.U64) (dialer : Term) (secret : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.harness.listener_signature ns early now window listener dialer secret msg =
      RustM.ok (if inside window msg.time_ms ∧
          verifies dialer (listenOpening early (start ns early) listener dialer msg) msg.sig then
        .some (.Signature (.Key listener)
          (listenSigned early (start ns early) now listener dialer secret msg))
        else .none) := by
  simp only [formal.harness.listener_signature, start_ok, listen_start_eq, bind_ok, listenStart]
  by_cases hw : inside window msg.time_ms <;>
    by_cases hv : verifies dialer (listenOpening early (start ns early) listener dialer msg)
      msg.sig = true <;> simp [hw, hv]

theorem listener_signature_binds_true (ns : Std.U64) (early : Bool) (now : Std.U64)
    (window : rules.Window) (listener : Std.U64) (dialer : Term) (secret : Std.Usize)
    (msg : rules.Syn Term Term) (ns' : Std.U64) (early' : Bool) (now' : Std.U64)
    (window' : rules.Window) (listener' : Std.U64) (dialer' : Term) (secret' : Std.Usize)
    (msg' : rules.Syn Term Term) :
    formal.claims.listener_signature_binds ns early now window listener dialer secret msg ns'
      early' now' window' listener' dialer' secret' msg' = RustM.ok true := by
  simp only [formal.claims.listener_signature_binds, listener_signature_eq, bind_ok]
  by_cases c1 : inside window msg.time_ms ∧
      verifies dialer (listenOpening early (start ns early) listener dialer msg) msg.sig = true
  · by_cases c2 : inside window' msg'.time_ms ∧
        verifies dialer' (listenOpening early' (start ns' early') listener' dialer' msg') msg'.sig
          = true
    · simp only [c1, c2]
      simp only [ne_ok, eq_ok, bind_ok]
      by_cases h : Term.Signature (.Key listener)
          (listenSigned early (start ns early) now listener dialer secret msg) =
        .Signature (.Key listener') (listenSigned early' (start ns' early') now' listener' dialer'
          secret' msg')
      · simp only [Term.Signature.injEq, Term.Key.injEq] at h
        obtain ⟨rfl, h⟩ := h
        cases early <;> cases early' <;> simp [listenSigned, listenOpening, start] at h <;>
          simp [h]
      · simp [h]
    · simp only [c1, c2, and_self, ↓reduceIte]
  · simp only [c1, ↓reduceIte]

theorem roles_sign_different_transcripts_true (ns : Std.U64) (early : Bool) (now : Std.U64)
    (dialer : Std.U64) (listener : Term) (secret : Std.Usize) (ns' : Std.U64) (early' : Bool)
    (now' : Std.U64) (window : rules.Window) (listener' : Std.U64) (dialer' : Term)
    (secret' : Std.Usize) (msg : rules.Syn Term Term) :
    formal.claims.roles_sign_different_transcripts ns early now dialer listener secret ns'
      early' now' window listener' dialer' secret' msg = RustM.ok true := by
  simp only [formal.claims.roles_sign_different_transcripts, listener_signature_eq,
    dialer_signature_eq, bind_ok]
  split_ifs <;> try simp only
  simp only [ne_ok]
  cases early <;> cases early' <;> simp [listenSigned, listenOpening, dialSigned, start]

end
end commonware_verification_sake.formal
