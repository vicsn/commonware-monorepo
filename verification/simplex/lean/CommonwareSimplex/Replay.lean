import CommonwareSimplex.Gen.Funs
import CommonwareVerification.Check

/-! # Journal replay and signing

Proves `publication_waits_for_sync`, `sync_releases_publication`, `pruning_preserves_anchor`, `skipped_vote_stays_retired`, `durable_anchor_survives_floor`, `replay_preserves_signing_reservations`, `crash_preserves_vote_discipline` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std
open commonware_verification_simplex.recovery
open commonware_verification_simplex.formal.environment commonware_verification_simplex.formal.environment.model

namespace commonware_verification_simplex.formal.claims.proofs

theorem publication_waits_for_sync_true : claim% publication_waits_for_sync := by
  rintro ⟨view⟩
  simp [publication_waits_for_sync, JournalWrites.new, JournalWrites.record_append,
    JournalWrites.can_publish, core.option.Option.is_none]

theorem sync_releases_publication_true : claim% sync_releases_publication := by
  rintro ⟨view⟩
  simp [sync_releases_publication, JournalWrites.new, JournalWrites.record_append,
    JournalWrites.impl.section, JournalWrites.record_sync, JournalWrites.can_publish,
    core.option.Option.is_none]

theorem pruning_preserves_anchor_true : claim% pruning_preserves_anchor := by
  rintro ⟨vote, finalized, retention⟩
  simp [pruning_preserves_anchor, retention_floor, above_finalized]
  have floor_le : (core.num.U64.saturating_sub finalized retention).val ≤ finalized.val := by
    change (BitVec.ofNat 64 (max 0 (finalized.val - retention.val))).toNat ≤ finalized.val
    simp only [BitVec.toNat_ofNat, Nat.zero_le, max_eq_right]
    exact (Nat.mod_le ..).trans (Nat.sub_le ..)
  split <;> (try split) <;> (try simp_all) <;> scalar_tac

theorem skipped_vote_stays_retired_true : claim% skipped_vote_stays_retired := by
  rintro ⟨vote, floor, finalized⟩
  simp [skipped_vote_stays_retired, above_finalized]
  scalar_tac

theorem durable_anchor_survives_floor_true : claim% durable_anchor_survives_floor := by
  rintro ⟨anchor, floor⟩
  simp [durable_anchor_survives_floor, replay.recovered_frontier, above_finalized, anchors_floor]
  split_ifs <;> simp (disch := omega) [*] <;> split_ifs <;> simp_all <;> omega

open commonware_verification_simplex.signing

theorem replay_preserves_signing_reservations_true :
    claim% replay_preserves_signing_reservations := by
  rintro ⟨⟨decision, notarized⟩, entry⟩
  cases decision <;> cases notarized <;> cases entry <;>
    simp [replay_preserves_signing_reservations, harness.copy_signing, replay.replay, Decision.is_pending,
      Decision.is_nullify, Decision.is_finalize, Signing.reserve_notarize,
      Signing.can_notarize, Signing.reserve_finalize, Signing.reserve_nullify,
      Signing.replay_notarize, Signing.replay_nullify, Signing.replay_finalize,
      core.option.Option.is_none]

open commonware_verification_simplex formal formal.claims formal.environment formal.environment.model

set_option maxHeartbeats 1000000 in
theorem crash_preserves_vote_discipline_true : claim% crash_preserves_vote_discipline := by
  rintro ⟨⟨view, anchor, retention, floor, synced⟩, first, candidate⟩
  have retained : (core.num.U64.saturating_sub anchor retention).val ≤ anchor.val := by
    change (BitVec.ofNat 64 (max 0 (anchor.val - retention.val))).toNat ≤ anchor.val
    simp only [BitVec.toNat_ofNat, Nat.zero_le, max_eq_right]
    exact (Nat.mod_le ..).trans (Nat.sub_le ..)
  cases first <;> cases candidate <;> cases synced <;>
    simp [crash_preserves_vote_discipline, terms.incompatible, replay.exposes_pair,
      replay.issue, replay.issues, replay.matches_vote,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, replay.recovered_frontier,
      replay.finalize_from_certificate, core.option.OptionShared0T.copied,
      slot_core.Slot.new, slot_core.Slot.replay_notarize, slot_core.Slot.try_record_verified,
      slot_core.Slot.update_certificate, slot_core.Slot.notarize_candidate,
      slot_core.Slot.finalize_candidate, slot_core.Slot.has_unequivocated_proposal,
      slot_core.Slot.impl.proposal, slot_core.Slot.impl.status, above_finalized, retention_floor,
      JournalWrites.new, JournalWrites.record_append, JournalWrites.record_sync,
      JournalWrites.can_publish, Signing.new, Signing.reserve_notarize, Signing.can_notarize,
      Signing.reserve_finalize, Signing.reserve_nullify, Decision.is_pending, Decision.is_finalize,
      Decision.is_nullify, Signing.replay_notarize, Signing.replay_nullify,
      Signing.replay_finalize, core.option.Option.is_some, core.option.Option.is_none,
      core.option.Option.as_ref, bind_ok] <;>
    (try split_ifs) <;> simp (disch := omega) [bind_ok, *] <;>
    (try split_ifs) <;> simp (disch := omega) [bind_ok, *] <;> omega

end commonware_verification_simplex.formal.claims.proofs
