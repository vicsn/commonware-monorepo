module
public import CommonwareSake.Native

/-! # P1: the window of accepted timestamps

Proves `listen_rejects_outside_window`, `dial_rejects_outside_window`,
`listen_accepts_inside_window` and `dial_accepts_inside_window` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

theorem listen_rejects_outside_window_true {T I P F X C E S G1 G2 : Type _}
    (ti : rules.Terms T X C E S) (ii : rules.Identity I X G1) (pi : rules.Peer P X G2)
    (fi : rules.Fresh F S) (terms : T) (context : rules.Context X I P) (fresh : F)
    (msg : rules.Syn E G2) :
    formal.claims.listen_rejects_outside_window ti ii pi fi terms context fresh msg =
      RustM.ok true := by
  simp only [formal.claims.listen_rejects_outside_window, formal.claims.terms.inside,
    rules.listen_start, rules.Window.contains]
  by_cases h1 : context.window.start.val ≤ msg.time_ms.val
  · by_cases h2 : msg.time_ms.val < context.window.end.val
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem dial_rejects_outside_window_true {T P X C E S G : Type _}
    (ti : rules.Terms T X C E S) (pi : rules.Peer P X G) (terms : T) (secret : S)
    (transcript : X) (peer : P) (window : rules.Window) (msg : rules.SynAck E G C) :
    formal.claims.dial_rejects_outside_window ti pi terms secret transcript peer window msg =
      RustM.ok true := by
  simp only [formal.claims.dial_rejects_outside_window, formal.claims.terms.inside,
    rules.dial_end, rules.Window.contains]
  by_cases h1 : window.start.val ≤ msg.time_ms.val
  · by_cases h2 : msg.time_ms.val < window.end.val
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem listen_accepts_inside_window_true (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (signer : Signer) (peer : Term) (fresh : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.listen_accepts_inside_window early transcript now window signer peer fresh
      msg = RustM.ok true := by
  simp only [formal.claims.listen_accepts_inside_window, formal.claims.terms.inside,
    rules.listen_start, rules.Window.contains]
  by_cases h1 : window.start.val ≤ msg.time_ms.val
  · by_cases h2 : msg.time_ms.val < window.end.val
    · simp [h1, h2]
      split_ifs <;> simp
    · simp [h1, h2]
  · simp [h1]

theorem dial_accepts_inside_window_true (secret : Std.Usize) (transcript peer : Term)
    (window : rules.Window) (msg : rules.SynAck Term Term Term) :
    formal.claims.dial_accepts_inside_window secret transcript peer window msg =
      RustM.ok true := by
  simp only [formal.claims.dial_accepts_inside_window, formal.claims.terms.inside,
    rules.dial_end, rules.Window.contains]
  by_cases h1 : window.start.val ≤ msg.time_ms.val
  · by_cases h2 : msg.time_ms.val < window.end.val
    · simp [h1, h2]
      split_ifs <;> simp
    · simp [h1, h2]
  · simp [h1]

end
end commonware_verification_sake.formal
