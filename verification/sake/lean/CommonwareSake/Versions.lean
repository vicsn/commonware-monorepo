module
public import CommonwareSake.Sanity

/-! # P13: versions do not mix

Proves `listener_rejects_other_version` and `dialer_rejects_other_version` of
`cryptography/src/handshake/sake/formal/claims.rs`: a peer of one version accepts a message of
the other only on a collision of the hash. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.hashed formal.model.trace formal.harness
@[expose] public section

variable {H D : Type _} {HI : formal.model.hashed.Hash H D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

theorem listener_rejects_other_version_true (law : Lawful HI A h) (ns : Std.U64) (early : Bool)
    (dialer listener : Std.U64) (dialerNow : Std.U64) (dialerSecret : Std.Usize)
    (listenerNow : Std.U64) (listenerWindow : rules.Window) (listenerSecret : Std.Usize) :
    formal.claims.listener_rejects_other_version HI A h ns early dialer listener dialerNow
      dialerSecret listenerNow listenerWindow listenerSecret = RustM.ok true := by
  cases early <;>
    simp [formal.claims.listener_rejects_other_version, formal.model.terms.start,
      formal.model.terms.identity, hdial_start_eq, hlisten_start_eq law, hListenStart,
      listen_checks_eq, is_collision_eq law, hverifies, dialSigned, listenOpening] <;>
    split_ifs <;> simp_all

theorem dialer_rejects_other_version_true (law : Lawful HI A h) (ns : Std.U64) (early : Bool)
    (dialer listener : Std.U64) (dialerNow : Std.U64) (dialerWindow : rules.Window)
    (dialerSecret : Std.Usize) (listenerNow : Std.U64) (listenerWindow : rules.Window)
    (listenerSecret : Std.Usize) (msg : rules.Syn Term Term) :
    formal.claims.dialer_rejects_other_version HI A h ns early dialer listener dialerNow
      dialerWindow dialerSecret listenerNow listenerWindow listenerSecret msg = RustM.ok true := by
  cases early <;>
    simp [formal.claims.dialer_rejects_other_version, formal.model.terms.start,
      formal.claims.terms.copy, formal.model.terms.identity, hdial_start_eq, hlisten_start_eq law,
      hListenStart] <;>
    split_ifs <;>
    simp [hdial_end_eq law, hDialEnd, is_collision_eq law, hverifies, hDialSignedBack, dialKept,
      dialSigned, listenSigned, listenOpening] <;>
    split_ifs <;> simp_all

end
end commonware_verification_sake.formal
