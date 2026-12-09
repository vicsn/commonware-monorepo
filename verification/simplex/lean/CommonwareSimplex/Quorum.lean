import CommonwareSimplex.Replay
import CommonwareVerification.Check

/-! # Certificate quorums

Proves `certified_quorum_exclusion`, `finalization_has_matching_notarization` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std
open commonware_verification_simplex formal formal.claims formal.environment formal.environment.model

namespace CommonwareSimplex.CertificateProof

private theorem output_of_spec {r : Result α} {P : α → Prop} (h : WP.spec r P) :
    ∃ x, r = .ok x ∧ P x := by
  cases r <;> simp_all

private theorem true_of_spec {r : Result Bool} (h : r ⦃ b => b = true ⦄) : r = .ok true := by
  obtain ⟨_, hr, rfl⟩ := output_of_spec h
  exact hr

private theorem symmetric_conflict (x y : terms.Statement)
    (h : terms.incompatible x y = .ok true) : terms.incompatible y x = .ok true := by
  cases x <;> cases y <;> simp_all [terms.incompatible] <;> omega

private theorem issues_from_fresh (request : terms.Statement) : ∃ s,
    (do
      let signing ← signing.Signing.new Unit Unit
      replay.issues signing request) = .ok (true, s) := by
  cases request <;>
    simp [signing.Signing.new, replay.issues, replay.issue, replay.matches_vote,
      replay.finalize_from_certificate, core.option.OptionShared0T.copied,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      slot_core.Slot.new, slot_core.Slot.try_record_verified, slot_core.Slot.update_certificate,
      slot_core.Slot.notarize_candidate, slot_core.Slot.finalize_candidate,
      slot_core.Slot.has_unequivocated_proposal, slot_core.Slot.impl.proposal,
      slot_core.Slot.impl.status, signing.Signing.reserve_notarize, signing.Signing.can_notarize,
      signing.Signing.reserve_finalize, signing.Signing.reserve_nullify, signing.Decision.is_pending,
      signing.Decision.is_nullify, signing.Decision.is_finalize, core.option.Option.is_some,
      core.option.Option.as_ref]

private theorem no_second (m : quorum.Member) (x y : terms.Statement)
    (h : terms.incompatible x y = .ok true) : quorum.second_issued m x y = .ok false := by
  cases hc : m.crash with
  | none =>
    cases x <;> cases y <;>
      simp_all [quorum.second_issued, terms.incompatible, replay.issues, replay.issue,
        replay.matches_vote, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        replay.finalize_from_certificate, core.option.OptionShared0T.copied,
        slot_core.Slot.new, slot_core.Slot.try_record_verified, slot_core.Slot.update_certificate,
        slot_core.Slot.notarize_candidate, slot_core.Slot.finalize_candidate,
        slot_core.Slot.has_unequivocated_proposal, slot_core.Slot.impl.proposal,
        slot_core.Slot.impl.status,
        signing.Signing.new, signing.Signing.reserve_notarize, signing.Signing.can_notarize,
        signing.Signing.reserve_finalize, signing.Signing.reserve_nullify, signing.Decision.is_pending,
        signing.Decision.is_nullify, signing.Decision.is_finalize, core.option.Option.is_some,
      core.option.Option.as_ref]
  | some c =>
    have H := claims.proofs.crash_preserves_vote_discipline_true ⟨c, x, y⟩
    simp [claims.crash_preserves_vote_discipline, h] at H
    generalize he : replay.exposes_pair c x y = res at H
    cases res using Result.cases <;> simp_all [quorum.second_issued]

private theorem count_prior_total (atView : U64) (v : alloc.vec.Vec (Option quorum.NotarizeReceipt))
    (subject : U64) (count : U32) (i : Usize) :
    ∃ k, quorum.admitted_before_loop atView v subject count i = .ok k := by
  rw [quorum.admitted_before_loop]
  split
  next guard =>
    have hi : i.val < v.length := guard
    obtain ⟨receipt, er, _⟩ := output_of_spec (alloc.vec.Vec.index_usize_spec v i hi)
    have er' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i = .ok receipt := er
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [er', bind_tc_ok]
    cases receipt with
    | none => simpa [ej] using count_prior_total atView v subject count j
    | some r =>
      by_cases h : r.subject = subject <;> by_cases t : r.issued_at.val < atView.val <;>
        simp [h,t,ej] <;> exact count_prior_total atView v subject _ j
  next => exact ⟨_, rfl⟩
termination_by v.length - i.val
decreasing_by all_goals simp only [alloc.vec.Vec.length] at * <;> scalar_tac

theorem prior_total (m : quorum.Member) (s : U64) (size q : U32) :
    ∃ b, quorum.admitted_before m s size q = .ok b := by
  obtain ⟨count, eqn⟩ := count_prior_total m.notarization_at m.notarize_receipts s 0#u32 0#usize
  unfold quorum.admitted_before
  simp [lift, eqn]
  split_ifs <;> simp (disch := omega) [*] <;> omega

theorem notarize_verified_fresh (localBuild : Bool) :
    harness.notarize_verified ⟨.Pending none none none, false⟩ localBuild =
      .ok (true, ⟨.Pending none none none, true⟩) := by
  cases localBuild <;>
    simp [harness.notarize_verified, slot_core.Slot.new, slot_core.Slot.try_record_verified,
      slot_core.Slot.update_vote, slot_core.Slot.mark_verified, slot_core.Slot.notarize_candidate,
      slot_core.Slot.impl.proposal, slot_core.Slot.impl.status,
      slot_core.Status.Insts.CoreCmpPartialEqStatus.eq, slot_core.Status.read_discriminant,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, BuiltinClone,
      signing.Signing.reserve_notarize, signing.Signing.can_notarize, signing.Decision.is_nullify,
      core.option.Option.as_ref, core.option.Option.is_some]

private theorem after_frontier_val (frontier view : U64) (h : frontier.val < view.val) :
    (core.num.U64.saturating_add frontier 1#u64).val = frontier.val + 1 := by
  have hview := view.bv.isLt
  change view.val < 2^64 at hview
  have hsum : frontier.val + 1 < 2^64 := by omega
  unfold core.num.U64.saturating_add UScalar.saturating_add
  change (BitVec.ofNat 64 (min (UScalar.max .U64) (frontier.val + 1))).toNat = _
  have fit : frontier.val + 1 ≤ UScalar.max .U64 := by scalar_tac
  rw [min_eq_right fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]

theorem blocking_timeout_some (start view frontier vote : U64) (hs : start.val ≤ vote.val)
    (hv : vote.val < view.val) (hf : frontier.val < vote.val) :
    harness.blocking_timeout start view frontier (some vote) = .ok (some vote) := by
  have hafter := after_frontier_val frontier view (by omega)
  have h₁ : ¬ view.val ≤ start.val := by omega
  have h₂ : ¬ view.val ≤ frontier.val + 1 := by omega
  have h₃ : frontier.val + 1 ≤ vote.val := by omega
  by_cases hstart : frontier.val + 1 < start.val <;>
    simp [harness.blocking_timeout, finality.blocking_nullify, lift, hafter, hstart,
      h₁, h₂, h₃, hs, hv,
      harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]

theorem blocking_timeout_healed (start view frontier vote : U64)
    (hf : vote.val ≤ frontier.val) (ha : frontier.val < view.val) :
    harness.blocking_timeout start view frontier (some vote) = .ok none := by
  have hafter := after_frontier_val frontier view ha
  have h₁ : ¬ frontier.val + 1 ≤ vote.val := by omega
  by_cases hstart : frontier.val + 1 < start.val
  · have h₂ : ¬ start.val ≤ vote.val := by omega
    simp [harness.blocking_timeout, finality.blocking_nullify, lift, hafter, hstart, h₂,
      harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]
  · simp [harness.blocking_timeout, finality.blocking_nullify, lift, hafter, hstart, h₁,
      harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]

set_option maxHeartbeats 1000000 in
private theorem supports_total (member : quorum.Member) (query : quorum.Query)
    (safe : ∀ x y, query = .Exclusion x y → terms.incompatible x y = .ok true)
    (boundTerm : ∀ start u v prior, query = .StableTerm start u v prior →
      start.val ≤ u.val ∧ u.val ≤ v.val ∧ prior.val < u.val) :
    ∃ a b w, quorum.supports member query = .ok (a,b) ∧
      quorum.has_witness member query = .ok w ∧
      (a = true → b = true → member.faulty = false → w = true) := by
  cases query with
  | Exclusion x y =>
    have xy := safe x y rfl
    have yx := symmetric_conflict x y xy
    obtain ⟨_, leftFresh⟩ := issues_from_fresh x
    obtain ⟨_, rightFresh⟩ := issues_from_fresh y
    simp [signing.Signing.new] at leftFresh rightFresh
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      cases ho : member.right_first <;>
      simp [quorum.supports, quorum.has_witness, hl, hr, hf, ho, signing.Signing.new,
        leftFresh, rightFresh, no_second member x y xy, no_second member y x yx]
  | Handoff parent payload size q =>
    obtain ⟨b, eb⟩ := prior_total member payload size q
    have rev : (parent = member.received_parent_view) ↔ (member.received_parent_view = parent) := eq_comm
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      cases he : member.certified <;> cases hp : member.local_early_leader <;>
      cases hc : member.crash <;> by_cases hv : member.received_parent_view = parent <;> cases b <;>
      simp [quorum.supports, quorum.has_witness, hf, hl, hr, he, hp, hv, hc,
        rev, eb, core.option.Option.is_some, core.option.Option.as_ref,
        finality.required_parent, finality.explicit_parent_ready, finality.matches_parent_payload,
        quorum.supports.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,
        quorum.supports.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        signing.Signing.new, notarize_verified_fresh, slot_core.Slot.new,
        slot_core.Slot.replay_notarize, slot_core.Slot.try_record_verified, signing.Signing.replay_notarize]
  | StableTerm start u v prior =>
    obtain ⟨starts, earlier, blocks⟩ := boundTerm start u v prior rfl
    by_cases same : u = v
    · cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
        simp [quorum.supports, quorum.has_witness, hl, hr, hf, same, signing.Signing.new,
          signing.Signing.reserve_nullify, signing.Signing.reserve_finalize, signing.Decision.is_finalize,
          signing.Decision.is_pending, signing.Decision.is_nullify]
    have strict : u.val < v.val := by scalar_tac
    have stops := blocking_timeout_some start v prior u starts strict blocks
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      cases hc : member.crash <;>
      simp [quorum.supports, quorum.has_witness, hl, hr, hf, same, hc, stops, signing.Signing.new,
        signing.Signing.reserve_nullify, signing.Signing.replay_nullify, signing.Signing.reserve_finalize,
        signing.Decision.is_finalize, signing.Decision.is_pending, signing.Decision.is_nullify,
        core.option.Option.is_some]
  | MatchingNotarization subject size q =>
    obtain ⟨prior, ep⟩ := prior_total member (member.observed.getD 0#u64) size q
    obtain ⟨witness, ew⟩ := prior_total member subject size q
    cases hn : member.observed with
    | none =>
      cases hf : member.faulty <;> cases hl : member.left <;>
        simp [quorum.supports, quorum.has_witness, hf, hl, hn]
    | some id =>
      simp [hn] at ep
      have select certified replayed : ∃ s,
          (do
            let signing ← signing.Signing.new Unit Unit
            replay.finalize_from_certificate signing id certified replayed) =
            .ok (if certified then some id else none, s) := by
        cases certified <;> cases replayed <;>
          (try (rename_i localSubject; by_cases he : id = localSubject)) <;>
          simp_all [replay.finalize_from_certificate, slot_core.Slot.new,
            slot_core.Slot.update_certificate, slot_core.Slot.replay_notarize,
            slot_core.Slot.try_record_verified, slot_core.Slot.finalize_candidate,
            slot_core.Slot.has_unequivocated_proposal, core.option.Option.is_some,
            core.option.OptionShared0T.copied, signing.Signing.new, signing.Signing.replay_notarize,
            signing.Signing.reserve_finalize, signing.Decision.is_pending]
      obtain ⟨_, selected⟩ := select member.certified member.replayed_notarize
      simp [signing.Signing.new] at selected
      cases hf : member.faulty <;> cases hl : member.left <;> cases hc : member.certified <;>
        by_cases hs : id = subject <;> cases prior <;> cases witness <;>
        simp_all [quorum.supports, quorum.has_witness, signing.Signing.new] <;>
        simp_all [quorum.admitted_before]

private theorem increment (x : U64) (b : Bool) (h : x.val < U64.max) :
    ∃ y : U64, x + UScalar.cast_fromBool .U64 b = Result.ok y ∧ y.val = x.val + b.toNat := by
  have hb := UScalar.cast_fromBool_bound_eq .U64 b
  have hs := U64.add_spec (x := x) (y := UScalar.cast_fromBool .U64 b) (by omega)
  cases he : x + UScalar.cast_fromBool .U64 b <;> simp_all

private theorem counts_loop_spec (members : Slice quorum.Member)
    (query : quorum.Query)
    (safe : ∀ x y, query = .Exclusion x y → terms.incompatible x y = .ok true)
    (boundTerm : ∀ start u v prior, query = .StableTerm start u v prior →
      start.val ≤ u.val ∧ u.val ≤ v.val ∧ prior.val < u.val) (fit : members.val.length ≤ U64.max)
    (l r f : U64) (i : Usize) (hi : i.val ≤ members.val.length)
    (hl : l.val ≤ i.val) (hr : r.val ≤ i.val) (hf : f.val ≤ i.val)
    (overlap : l.val + r.val ≤ i.val + f.val) :
    ∃ o, quorum.counts_loop members query l r f i = .ok o ∧
      ∀ x y z, o = some (x, y, z) → x.val + y.val ≤ members.val.length + z.val := by
  rw [quorum.counts_loop]
  split
  next guard =>
    have hlt : i.val < members.val.length := guard
    let member := members.val[i.val]
    have read : members.index_usize i = .ok member := by
      have hs := Slice.index_usize_spec members i hlt
      cases he : members.index_usize i <;> simp_all [member]
    obtain ⟨a, b, w, hw, ew, witness⟩ := supports_total member query safe boundTerm
    simp [read, hw, ew]
    split
    next => exact ⟨none, rfl, by simp⟩
    next noOverlap =>
      obtain ⟨l', el, vl⟩ := increment l a (by omega)
      obtain ⟨r', er, vr⟩ := increment r b (by omega)
      obtain ⟨f', ef, vf⟩ := increment f member.faulty (by omega)
      have hsize := Slice.length_ineq members
      have hs := Usize.add_spec (x := i) (y := 1#usize) (by change i.val + 1 ≤ Usize.max; omega)
      obtain ⟨j, ej, vj⟩ : ∃ j : Usize, i + 1#usize = Result.ok j ∧ j.val = i.val + 1 := by
        cases he : i + 1#usize <;> simp_all
      have hflags : a.toNat + b.toNat ≤ 1 + member.faulty.toNat := by
        cases a <;> cases b <;> cases w <;> cases h : member.faulty <;> simp_all
      have ha : a.toNat ≤ 1 := by cases a <;> decide
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have hc : member.faulty.toNat ≤ 1 := by cases member.faulty <;> decide
      simpa [lift, el, er, ef, ej] using
        counts_loop_spec members query safe boundTerm fit l' r' f' j
          (by omega) (by omega) (by omega) (by omega) (by omega)
  next guard =>
    have hge : ¬ i.val < members.val.length := guard
    exact ⟨some (l, r, f), rfl, by
      intro x y z h
      cases h
      omega⟩
termination_by members.val.length - i.val
decreasing_by omega

private theorem counts_spec (members : Slice quorum.Member) (query : quorum.Query)
    (safe : ∀ x y, query = .Exclusion x y → terms.incompatible x y = .ok true)
    (boundTerm : ∀ start u v prior, query = .StableTerm start u v prior →
      start.val ≤ u.val ∧ u.val ≤ v.val ∧ prior.val < u.val) (fit : members.val.length ≤ U64.max) :
    ∃ o, quorum.counts members query = .ok o ∧
      ∀ x y z, o = some (x, y, z) → x.val + y.val ≤ members.val.length + z.val :=
  counts_loop_spec members query safe boundTerm fit 0#u64 0#u64 0#u64 0#usize
    (by simp) (by simp) (by simp) (by simp) (by simp)

theorem threshold_spec (n : U32) (pos : 0 < n.val) :
    ∃ f q : U32, threshold.max_faults_3f1 n = .ok f ∧ threshold.quorum_size n f = .ok q ∧
      f.val = (n.val - 1) / 3 ∧ q.val = n.val - f.val := by
  have hf : threshold.max_faults_3f1 n ⦃ f => f.val = (n.val - 1) / 3 ⦄ := by
    unfold threshold.max_faults_3f1
    step*
  obtain ⟨f, ef, vf⟩ := output_of_spec hf
  have hq : threshold.quorum_size n f ⦃ q => q.val = n.val - f.val ⦄ := by
    unfold threshold.quorum_size
    step*
  obtain ⟨q, eq, vq⟩ := output_of_spec hq
  exact ⟨f, q, ef, eq, vf, vq⟩

private theorem incompatible_total (left right : terms.Statement) :
    ∃ b, terms.incompatible left right = .ok b := by
  cases left <;> cases right <;> exact ⟨_, rfl⟩

end CommonwareSimplex.CertificateProof

open CommonwareSimplex.CertificateProof
namespace commonware_verification_simplex.formal.claims.proofs

theorem certified_quorum_exclusion.rejected_query (n : U32) (members : Slice quorum.Member)
    (query : quorum.Query)
    (safe : ∀ x y, query = .Exclusion x y → terms.incompatible x y = .ok true)
    (boundTerm : ∀ start u v prior, query = .StableTerm start u v prior →
      start.val ≤ u.val ∧ u.val ≤ v.val ∧ prior.val < u.val) :
    quorum.certified_query n members query = .ok false := by
  unfold quorum.certified_query
  split
  · rfl
  rename_i nz
  by_cases fits : members.length = n.val
  case neg => simp [lift, fits]
  obtain ⟨o, hc, bound⟩ := counts_spec members query safe boundTerm (by scalar_tac)
  obtain ⟨f, q, ef, eq, vf, vq⟩ := threshold_spec n (by scalar_tac)
  cases o with
  | none => simp [hc, lift]
  | some t =>
    obtain ⟨l,r,faulty⟩ := t
    specialize bound l r faulty rfl
    simp [hc, ef, eq, lift]
    scalar_tac

theorem certified_quorum_exclusion.incompatible_pair (n : U32) (members : Slice quorum.Member)
    (left right : terms.Statement) (h : terms.incompatible left right = .ok true) :
    quorum.certified_pair n members left right = .ok false :=
  certified_quorum_exclusion.rejected_query n members (.Exclusion left right)
    (by rintro _ _ e; cases e; exact h) (by intros; contradiction)

theorem certified_quorum_exclusion_true : claim% certified_quorum_exclusion := by
  rintro ⟨n, members, left, right⟩
  obtain ⟨b, h⟩ := incompatible_total left right
  cases b
  · simp [certified_quorum_exclusion, h]
  · simp [certified_quorum_exclusion, h, certified_quorum_exclusion.incompatible_pair n members.deref left right h]

theorem finalization_has_matching_notarization_true : claim% finalization_has_matching_notarization := by
  rintro ⟨n, members, subject⟩
  simp only [finalization_has_matching_notarization]
  split
  · rfl
  rename_i nz
  apply true_of_spec
  step
  split
  · simp
  rename_i sizeEq
  have size : members.deref.length = n.val := by scalar_tac
  obtain ⟨f, q, ef, eq, vf, vq⟩ := threshold_spec n (by scalar_tac)
  obtain ⟨o, hc, bound⟩ := counts_spec members.deref (.MatchingNotarization subject n q) (by intros; contradiction) (by intros; contradiction) (by scalar_tac)
  cases o with
  | none => simp [ef, eq, hc]
  | some t =>
    obtain ⟨l, r, faulty⟩ := t
    have bound := bound l r faulty rfl
    simp [hc, ef, eq]
    step*
    scalar_tac

end commonware_verification_simplex.formal.claims.proofs
