import CommonwareSimplex.Gen.Funs
import CommonwareVerification.Check

/-! # Signer reservations

Proves `signer_discipline`, `permissive_signing`, `finalize_other_notarized_subject`, `withhold_finalize_on_equivocation` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std
open commonware_verification_simplex formal formal.claims formal.environment formal.environment.model

namespace commonware_verification_simplex.formal.claims.proofs

theorem signer_discipline_true : claim% signer_discipline := by
  rintro T L ⟨state, request⟩
  obtain ⟨decision, voted⟩ := state
  cases request <;> cases decision <;> casesm* Bool <;>
      simp [signer_discipline, harness.reserve, signing.Signing.reserve_notarize,
        signing.Signing.can_notarize, signing.Signing.reserve_nullify,
        signing.Signing.reserve_finalize, signing.Decision.is_pending,
        signing.Decision.is_nullify, signing.Decision.is_finalize]

theorem permissive_signing_true : claim% permissive_signing := by
  intro _
  simp [permissive_signing, harness.reserve, signing.Signing.new,
    signing.Signing.reserve_notarize, signing.Signing.can_notarize,
    signing.Signing.reserve_nullify, signing.Signing.reserve_finalize,
    signing.Decision.is_pending, signing.Decision.is_nullify, signing.Decision.is_finalize]

theorem finalize_other_notarized_subject_true : claim% finalize_other_notarized_subject := by
  rintro ⟨a, b⟩
  by_cases h : a = b <;> simp [finalize_other_notarized_subject, h, Ne.symm,
    signing.Decision.is_pending, signing.Signing.new, signing.Signing.reserve_finalize,
    signing.Signing.replay_notarize, slot_core.Slot.new, slot_core.Slot.has_unequivocated_proposal,
    slot_core.Slot.finalize_candidate, slot_core.Slot.try_record_verified,
    slot_core.Slot.update_certificate, core.option.Option.is_some]

theorem withhold_finalize_on_equivocation_true : claim% withhold_finalize_on_equivocation := by
  rintro ⟨a, b⟩
  by_cases h : a = b <;> simp [withhold_finalize_on_equivocation, h, Ne.symm,
    core.option.Option.as_ref, signing.Decision.is_pending, signing.Decision.is_nullify,
    signing.Signing.new, signing.Signing.can_notarize, signing.Signing.reserve_notarize,
    signing.Signing.reserve_finalize, slot_core.Slot.new, slot_core.Slot.impl.proposal,
    slot_core.Slot.impl.status, slot_core.Slot.has_unequivocated_proposal,
    slot_core.Slot.notarize_candidate, slot_core.Slot.finalize_candidate,
    slot_core.Slot.try_record_verified, slot_core.Slot.update_certificate,
    core.option.Option.is_some, core.option.Option.is_none]

end commonware_verification_simplex.formal.claims.proofs
