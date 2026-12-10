module
public import CommonwareSake.Sanity

/-! # Versions do not mix

Proves `listener_rejects_other_version` and `dialer_rejects_other_version` of
`cryptography/src/handshake/sake/formal/claims.rs`: a peer of one version accepts a message of
the other only on a collision of the hash. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : rules.Exchange K Term Term Std.Usize} {k : K}

theorem listener_rejects_other_version_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.Handshake) :
    formal.claims.listener_rejects_other_version HI KI A h k input = RustM.ok true := by
  obtain ⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩ := input
  cases early <;>
    simp [formal.claims.listener_rejects_other_version, formal.environment.model.symbolic.start,
      formal.environment.model.symbolic.identity, kdial_start_eq kl, klisten_start_eq law kl, kListenStart,
      listen_checks_eq, is_collision_eq law, hverifies, dialSignedK, listenOpening] <;>
    split_ifs <;> simp_all

theorem dialer_rejects_other_version_true (law : Lawful HI A h) (kl : KLawful KI k) (input : formal.claims.inputs.DialerRejectsOtherVersion) :
    formal.claims.dialer_rejects_other_version HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩, msg⟩ := input
  cases early <;>
    simp [formal.claims.dialer_rejects_other_version, formal.environment.model.symbolic.start,
      formal.environment.model.symbolic.identity, kdial_start_eq kl, klisten_start_eq law kl,
      kListenStart] <;>
    split_ifs <;>
    simp [kdial_end_eq law kl, kDialEnd, is_collision_eq law, hverifies, hDialSignedBack, dialKeptK,
      dialSignedK, listenSignedK, listenOpening] <;>
    split_ifs <;> (try split) <;> simp_all

end
end commonware_verification_sake.formal
