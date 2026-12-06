module
public import CommonwareSake.Steps

/-! # P13: versions do not mix

Proves `listener_rejects_other_version` and `dialer_rejects_other_version` of
`cryptography/src/handshake/sake/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

theorem listener_rejects_other_version_true (ns : Std.U64) (early : Bool) (dialer listener : Std.U64)
    (dialerNow : Std.U64) (dialerSecret : Std.Usize) (listenerNow : Std.U64)
    (listenerWindow : rules.Window) (listenerSecret : Std.Usize) :
    formal.claims.listener_rejects_other_version ns early dialer listener dialerNow dialerSecret
      listenerNow listenerWindow listenerSecret = RustM.ok true := by
  simp only [formal.claims.listener_rejects_other_version, formal.model.terms.start,
    formal.model.terms.identity, bind_ok, dial_start_eq, listen_start_eq, listenStart]
  cases early <;>
    simp [verifies, listenOpening, dialSigned]
  all_goals split_ifs <;> simp

theorem dialer_rejects_other_version_true (ns : Std.U64) (early : Bool) (dialer listener : Std.U64)
    (dialerNow : Std.U64) (dialerWindow : rules.Window) (dialerSecret : Std.Usize)
    (listenerNow : Std.U64) (listenerWindow : rules.Window) (listenerSecret : Std.Usize)
    (msg : rules.Syn Term Term) :
    formal.claims.dialer_rejects_other_version ns early dialer listener dialerNow dialerWindow
      dialerSecret listenerNow listenerWindow listenerSecret msg = RustM.ok true := by
  simp only [formal.claims.dialer_rejects_other_version, formal.model.terms.start, formal.claims.terms.copy,
    formal.model.terms.identity, bind_ok, dial_start_eq, listen_start_eq, listenStart]
  cases early <;> split_ifs <;>
    simp [dial_end_eq, dialEnd, verifies, dialSignedBack, dialKept, dialSigned, listenSigned,
      listenOpening]
  all_goals split_ifs <;> simp

end
end commonware_verification_sake.formal
