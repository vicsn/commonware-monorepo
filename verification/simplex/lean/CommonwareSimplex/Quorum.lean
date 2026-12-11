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

private theorem matches_vote_eq (a b : terms.Statement) :
    replay.matches_vote a b = .ok (@ite Bool (a = b) (Classical.propDecidable _) true false) := by
  classical
  cases a <;> cases b <;> simp [replay.matches_vote]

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
    cases hp : replay.published_pair c x y using Result.cases <;>
      simp [claims.crash_preserves_vote_discipline, hp] at H
    rename_i pair
    cases pair with
    | none => simp [quorum.second_issued, hc, replay.exposes_pair, hp]
    | some p =>
      obtain ⟨live, later⟩ := p
      classical
      by_cases hl : live = x <;> by_cases hr : later = y
      all_goals
        simp_all [quorum.second_issued, replay.exposes_pair, matches_vote_eq]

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
    simp only [er', bind_ok]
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

theorem after_frontier_val (frontier view : U64) (h : frontier.val < view.val) :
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
    simp [harness.blocking_timeout, finality.blocking_nullify, finality.blocking_nullify_start, lift, hafter, hstart,
      h₁, h₂, h₃, hs, hv,
      harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]

theorem blocking_timeout_healed (start view frontier vote : U64)
    (hf : vote.val ≤ frontier.val) (ha : frontier.val < view.val) :
    harness.blocking_timeout start view frontier (some vote) = .ok none := by
  have hafter := after_frontier_val frontier view ha
  have h₁ : ¬ frontier.val + 1 ≤ vote.val := by omega
  by_cases hstart : frontier.val + 1 < start.val
  · have h₂ : ¬ start.val ≤ vote.val := by omega
    by_cases empty : view.val ≤ start.val <;>
      simp [harness.blocking_timeout, finality.blocking_nullify, finality.blocking_nullify_start, lift, hafter, hstart, h₂, empty,
        harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]
  · by_cases empty : view.val ≤ frontier.val + 1 <;>
      simp [harness.blocking_timeout, finality.blocking_nullify, finality.blocking_nullify_start, lift, hafter, hstart, h₁, empty,
        harness.blocking_timeout.closure.Insts.CoreOpsFunctionFnOncePairU64U64OptionU64.call_once]

private abbrev exclusionInst := quorum.Exclusion.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair
private abbrev handoffInst := quorum.Handoff.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair
private abbrev stabletermInst := quorum.StableTerm.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair

private def Sound {P : Type} (impl : quorum.Pair P) (pair : P) : Prop :=
  ∀ member : quorum.Member, ∃ a b w, impl.supports pair member = .ok (a,b) ∧
    impl.witness pair member = .ok w ∧
    (a = true → b = true → member.faulty = false → w = true)

private theorem exclusion_sound (x y : terms.Statement) (xy : terms.incompatible x y = .ok true) :
    Sound exclusionInst (x,y) := by
  intro member
  have yx := symmetric_conflict x y xy
  obtain ⟨_, leftFresh⟩ := issues_from_fresh x
  obtain ⟨_, rightFresh⟩ := issues_from_fresh y
  simp [signing.Signing.new] at leftFresh rightFresh
  cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
    cases ho : member.right_first <;>
    simp [exclusionInst, quorum.Exclusion.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.supports, quorum.Exclusion.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.witness, hl, hr, hf, ho, signing.Signing.new,
      leftFresh, rightFresh, no_second member x y xy, no_second member y x yx]

private theorem handoff_sound (parent payload : U64) (size q : U32) :
    Sound handoffInst ⟨parent,payload,size,q⟩ := by
  intro member
  obtain ⟨b, eb⟩ := prior_total member payload size q
  have rev : (parent = member.received_parent_view) ↔ (member.received_parent_view = parent) := eq_comm
  cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
    cases he : member.certified <;> cases hp : member.local_early_leader <;>
    cases hc : member.crash <;> by_cases hv : member.received_parent_view = parent <;> cases b <;>
    simp [handoffInst, quorum.Handoff.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.supports, quorum.Handoff.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.witness, hf, hl, hr, he, hp, hv, hc,
      rev, eb, quorum.Handoff.anchored, core.option.Option.is_some, core.option.Option.as_ref,
      finality.required_parent, finality.explicit_parent_ready, finality.matches_parent_payload,
      quorum.PairHandoff.supports.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,
      quorum.PairHandoff.supports.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      signing.Signing.new, notarize_verified_fresh, slot_core.Slot.new,
      slot_core.Slot.replay_notarize, slot_core.Slot.try_record_verified, signing.Signing.replay_notarize]

private theorem stable_sound (start u v prior : U64)
    (starts : start.val ≤ u.val) (earlier : u.val ≤ v.val) (blocks : prior.val < u.val) :
    Sound stabletermInst ⟨start,u,v,prior⟩ := by
  intro member
  by_cases same : u = v
  · cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      simp [stabletermInst, quorum.StableTerm.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.supports, quorum.StableTerm.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.witness, hl, hr, hf, same, signing.Signing.new,
        signing.Signing.reserve_nullify, signing.Signing.reserve_finalize, signing.Decision.is_finalize,
        signing.Decision.is_pending, signing.Decision.is_nullify]
  have strict : u.val < v.val := by scalar_tac
  have stops := blocking_timeout_some start v prior u starts strict blocks
  cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
    cases hc : member.crash <;>
    simp [stabletermInst, quorum.StableTerm.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.supports, quorum.StableTerm.Insts.Commonware_verification_simplexFormalEnvironmentModelQuorumPair.witness, hl, hr, hf, same, hc, stops, signing.Signing.new,
      signing.Signing.reserve_nullify, signing.Signing.replay_nullify, signing.Signing.reserve_finalize,
      signing.Decision.is_finalize, signing.Decision.is_pending, signing.Decision.is_nullify,
      core.option.Option.is_some]

set_option maxHeartbeats 1000000 in
theorem matching_sound (member : quorum.Member) (subject : U64) (size q : U32) :
    ∃ issued witness, quorum.matching_finalize member subject size q = .ok issued ∧
      quorum.matching_observation member subject size q = .ok witness ∧
      (issued = true → member.faulty = false → witness = true) := by
  obtain ⟨prior, ep⟩ := prior_total member (member.observed.getD 0#u64) size q
  obtain ⟨witness, ew⟩ := prior_total member subject size q
  cases hn : member.observed with
  | none =>
    cases hf : member.faulty <;> cases hl : member.left <;>
      simp [quorum.matching_finalize, quorum.matching_observation, hf, hl, hn]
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
      simp_all [quorum.matching_finalize, quorum.matching_observation, signing.Signing.new] <;>
      simp_all [quorum.admitted_before]

private theorem increment (x : U64) (b : Bool) (h : x.val < U64.max) :
    ∃ y : U64, x + UScalar.cast_fromBool .U64 b = Result.ok y ∧ y.val = x.val + b.toNat := by
  have hb := UScalar.cast_fromBool_bound_eq .U64 b
  have hs := U64.add_spec (x := x) (y := UScalar.cast_fromBool .U64 b) (by omega)
  cases he : x + UScalar.cast_fromBool .U64 b <;> simp_all

private theorem counts_loop_spec (members : Slice quorum.Member)
    {P : Type} (impl : quorum.Pair P) (pair : P) (sound : Sound impl pair) (fit : members.val.length ≤ U64.max)
    (l r f : U64) (i : Usize) (hi : i.val ≤ members.val.length)
    (hl : l.val ≤ i.val) (hr : r.val ≤ i.val) (hf : f.val ≤ i.val)
    (overlap : l.val + r.val ≤ i.val + f.val) :
    ∃ o, quorum.counts_loop impl members pair l r f i = .ok o ∧
      ∀ x y z, o = some (x, y, z) → x.val + y.val ≤ members.val.length + z.val := by
  rw [quorum.counts_loop]
  split
  next guard =>
    have hlt : i.val < members.val.length := guard
    let member := members.val[i.val]
    have read : members.index_usize i = .ok member := by
      have hs := Slice.index_usize_spec members i hlt
      cases he : members.index_usize i <;> simp_all [member]
    obtain ⟨a, b, w, hw, ew, witness⟩ := sound member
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
        counts_loop_spec members impl pair sound fit l' r' f' j
          (by omega) (by omega) (by omega) (by omega) (by omega)
  next guard =>
    have hge : ¬ i.val < members.val.length := guard
    exact ⟨some (l, r, f), rfl, by
      intro x y z h
      cases h
      omega⟩
termination_by members.val.length - i.val
decreasing_by omega

private theorem counts_spec (members : Slice quorum.Member)
    {P : Type} (impl : quorum.Pair P) (pair : P) (sound : Sound impl pair) (fit : members.val.length ≤ U64.max) :
    ∃ o, quorum.counts impl members pair = .ok o ∧
      ∀ x y z, o = some (x, y, z) → x.val + y.val ≤ members.val.length + z.val :=
  counts_loop_spec members impl pair sound fit 0#u64 0#u64 0#u64 0#usize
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

private theorem rejected_pair {P : Type} (impl : quorum.Pair P) (pair : P)
    (sound : Sound impl pair) (n : U32) (members : Slice quorum.Member) :
    quorum.certified impl n members pair = .ok false := by
  unfold quorum.certified
  split
  · rfl
  rename_i nz
  by_cases fits : members.length = n.val
  case neg => simp [lift, fits]
  obtain ⟨o, hc, bound⟩ := counts_spec members impl pair sound (by scalar_tac)
  obtain ⟨f, q, ef, eq, vf, vq⟩ := threshold_spec n (by scalar_tac)
  cases o with
  | none => simp [hc, lift]
  | some t =>
    obtain ⟨l,r,faulty⟩ := t
    specialize bound l r faulty rfl
    simp [hc, ef, eq, lift]
    scalar_tac

theorem stable_rejected (n : U32) (members : Slice quorum.Member) (start u v prior : U64)
    (starts : start.val ≤ u.val) (earlier : u.val ≤ v.val) (blocks : prior.val < u.val) :
    quorum.certified_stable n members ⟨start,u,v,prior⟩ = .ok false :=
  rejected_pair stabletermInst _ (stable_sound _ _ _ _ starts earlier blocks) n members

theorem unanchored_rejected (n : U32) (members : Slice quorum.Member) (parent payload : U64)
    (size q : U32) :
    quorum.certified_unanchored n members ⟨parent,payload,size,q⟩ = .ok false :=
  rejected_pair handoffInst _ (handoff_sound _ _ _ _) n members

private theorem sat_add_u32 (a b : U32) :
    (core.num.U32.saturating_add a b).val = min U32.max (a.val + b.val) := by
  unfold core.num.U32.saturating_add UScalar.saturating_add UScalar.val
  simp only [BitVec.toNat_ofNat, UScalar.max_UScalarTy_U32_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt ((Nat.min_le_left ..).trans_lt (by rw [U32.max_eq]; decide))

private theorem add_count_mono (a b : U32) (x y : Bool)
    (hab : a.val ≤ b.val) (hxy : x.toNat ≤ y.toNat) :
    (core.num.U32.saturating_add a (UScalar.cast_fromBool .U32 x)).val ≤
      (core.num.U32.saturating_add b (UScalar.cast_fromBool .U32 y)).val := by
  simp only [sat_add_u32, UScalar.cast_fromBool_val_eq, Nat.le_min]
  exact ⟨Nat.min_le_left .., (Nat.min_le_right ..).trans (by omega)⟩

private theorem unmatched_loop (n : U32) (members : Slice quorum.Member) (subject : U64)
    (f q shares faults : U32) (i : Usize) (h : shares.val ≤ faults.val) (bound : f.val < q.val) :
    quorum.unmatched_finalization_loop n members subject f q shares faults i = .ok false := by
  rw [quorum.unmatched_finalization_loop]
  split
  next guard =>
    obtain ⟨member, er, _⟩ := output_of_spec (Slice.index_usize_spec members i guard)
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨issued,witness,ei,ew,sound⟩ := matching_sound member subject n q
    simp only [er, ei, ew, bind_ok]
    split
    · rfl
    next notWitness =>
      have bit : issued.toNat ≤ member.faulty.toNat := by
        cases issued <;> cases hf : member.faulty <;> simp_all
      simpa [lift, ej] using unmatched_loop n members subject f q _ _ j
        (add_count_mono shares faults issued member.faulty h bit) bound
  next =>
    split
    next le =>
      have le' : faults.val ≤ f.val := le
      simp [show shares.val < q.val by omega]
    next => rfl
termination_by members.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

private theorem successful_bind {r : Result α} {f : α → Result β} {b : β}
    (h : (r >>= f) = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r using Result.cases <;> simp_all

def Finalizer (members : Slice quorum.Member) (shares : Slice Bool)
    (n : U32) (subject : U64) (q : U32) (signer : Usize) : Prop :=
  ∃ m, signer.val < members.length ∧ members.index_usize signer = .ok m ∧
    shares.index_usize signer = .ok true ∧ m.faulty = false ∧
    quorum.matching_finalize m subject n q = .ok true

private theorem finalizer_sound (members : Slice quorum.Member) (finalizers : Slice Bool)
    (subject : U64) (n f q shares faults : U32) (i : Usize) (current : Option Usize)
    (signer : Usize) (fit : finalizers.length = members.length)
    (inv : ∀ j, current = some j → Finalizer members finalizers n subject q j)
    (run : quorum.honest_finalizer_loop members finalizers subject n f q shares faults i current =
      .ok (some signer)) : Finalizer members finalizers n subject q signer := by
  rw [quorum.honest_finalizer_loop] at run
  split at run
  next guard =>
    have hi : i.val < members.length := guard
    obtain ⟨m, em, _⟩ := output_of_spec (Slice.index_usize_spec members i guard)
    obtain ⟨share, es, _⟩ := output_of_spec (Slice.index_usize_spec finalizers i (by omega))
    obtain ⟨issued, _, ei, _, _⟩ := matching_sound m subject n q
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [em, es, ei, bind_ok] at run
    split at run
    · simp at run
    next available =>
      have hissued : share = true → issued = true := by cases share <;> cases issued <;> simp_all
      by_cases hs : share = true ∧ m.faulty = false
      · have hrecord := And.intro hs.1 hs.2
        simp [hrecord, lift, ej] at run
        exact finalizer_sound members finalizers subject n f q _ _ j (some i) signer fit
          (by intro k eq; cases eq; exact ⟨m, guard, em, by simpa [hs.1] using es, hs.2, by simpa [hissued hs.1] using ei⟩) run
      · simp [hs, lift, ej] at run
        exact finalizer_sound members finalizers subject n f q _ _ j current signer fit inv run
  next =>
    split at run <;> try (simp at run; done)
    split at run <;> try (simp at run; done)
    exact inv signer (Result.ok_injective run)
termination_by members.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

def Notarizer (members : Slice quorum.Member) (finalizer : quorum.Member)
    (subject : U64) (signer : Usize) (atView : U64) : Prop :=
  ∃ m receipt, signer.val < members.length ∧ members.index_usize signer = .ok m ∧
    m.faulty = false ∧ finalizer.notarize_receipts.index (core.slice.index.SliceIndexUsizeSlice _) signer =
      .ok (some receipt) ∧ receipt.subject = subject ∧ receipt.issued_at = atView ∧
    atView.val < finalizer.notarization_at.val

private theorem notarizer_sound (members : Slice quorum.Member) (member : quorum.Member)
    (subject : U64) (i signer : Usize) (atView : U64) (fit : member.notarize_receipts.length = members.length)
    (run : quorum.honest_notarizer_loop members member subject i = .ok (some (signer, atView))) :
    Notarizer members member subject signer atView := by
  rw [quorum.honest_notarizer_loop] at run
  split at run
  next guard =>
    have hi : i.val < members.length := guard
    obtain ⟨m, em, _⟩ := output_of_spec (Slice.index_usize_spec members i guard)
    obtain ⟨receipt, er, _⟩ := output_of_spec (alloc.vec.Vec.index_usize_spec member.notarize_receipts i (by omega))
    have er' : member.notarize_receipts.index (core.slice.index.SliceIndexUsizeSlice _) i = .ok receipt := er
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    cases bad : m.faulty
    case true =>
      simp [em, bad, ej] at run
      exact notarizer_sound members member subject j signer atView fit run
    case false =>
      cases receipt with
      | none =>
        simp [em, bad, er', ej] at run
        exact notarizer_sound members member subject j signer atView fit run
      | some share =>
        by_cases same : share.subject = subject <;>
          by_cases early : share.issued_at.val < member.notarization_at.val <;>
          simp [em, bad, er', ej, same, early] at run
        · obtain ⟨rfl, rfl⟩ := run
          exact ⟨m, share, guard, em, bad, er', same, rfl, early⟩
        all_goals exact notarizer_sound members member subject j signer atView fit run
  next => simp at run
termination_by members.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

private theorem observation_bounds (member : quorum.Member) (subject : U64) (n q : U32)
    (run : quorum.matching_observation member subject n q = .ok true) :
    member.notarize_receipts.length = n.val ∧ member.notarization_at.val < member.finalize_at.val := by
  cases member with
  | mk faulty left right rightFirst crash observed replayed certified finalizeAt admittedAt early parent receipts =>
    cases observed with
    | none => simp [quorum.matching_observation] at run
    | some id =>
      by_cases equal : id = subject
      · have accepted := run
        simp only [quorum.matching_observation, equal, if_pos, bind_ok] at accepted
        simp only [quorum.admitted_before, lift, bind_ok] at accepted
        split at accepted <;> try (simp at accepted; done)
        split at accepted <;> try (simp at accepted; done)
        constructor <;> scalar_tac
      · simp [quorum.matching_observation, equal] at run

theorem matching_witness_sound (n : U32) (members : Slice quorum.Member) (finalizers : Slice Bool)
    (subject : U64) (w : quorum.MatchingWitness)
    (run : quorum.matching_witness n members finalizers subject = .ok (some w)) :
    w.subject = subject ∧ w.notarize_at.val < w.admitted_at.val ∧
    w.admitted_at.val < w.finalize_at.val ∧ w.finalizer.val < members.length ∧
    w.notarizer.val < members.length ∧
    (∃ f q m, threshold.max_faults_3f1 n = .ok f ∧ threshold.quorum_size n f = .ok q ∧
      members.index_usize w.finalizer = .ok m ∧
      Finalizer members finalizers n subject q w.finalizer ∧
      Notarizer members m subject w.notarizer w.notarize_at ∧
      w.admitted_at = m.notarization_at ∧ w.finalize_at = m.finalize_at) := by
  unfold quorum.matching_witness at run
  split at run
  · simp at run
  rename_i nz
  simp only [lift, bind_ok] at run
  split at run <;> try (simp at run; done)
  rename_i membersFit
  split at run <;> try (simp at run; done)
  rename_i finalizersFit
  have ms : members.length = n.val := by scalar_tac
  have fs : finalizers.length = members.length := by scalar_tac
  obtain ⟨f,q,ef,eq,_,_⟩ := threshold_spec n (by scalar_tac)
  simp only [ef, eq, bind_ok] at run
  obtain ⟨selected, sel, run⟩ := successful_bind run
  cases selected with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
  | some signer =>
    have fin := finalizer_sound members finalizers subject n f q 0#u32 0#u32 0#usize none signer
      fs (by simp) sel
    obtain ⟨m, mi, em, _, _, _⟩ := show Finalizer members finalizers n subject q signer from fin
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, em] at run
    obtain ⟨observed, obs, run⟩ := successful_bind run
    cases observed <;> simp at run
    obtain ⟨receipt, early, run⟩ := successful_bind run
    cases receipt with
    | none =>
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
    | some pair =>
      obtain ⟨notarizer, issued⟩ := pair
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at run
      subst w
      obtain ⟨size, ordered⟩ := observation_bounds m subject n q obs
      have no := notarizer_sound members m subject 0#usize notarizer issued (by omega) early
      obtain ⟨_, _, hi, _, _, _, _, _, ht⟩ :=
        show Notarizer members m subject notarizer issued from no
      exact ⟨rfl, ht, ordered, mi, hi, f, q, m, ef, eq, em, fin, no, rfl, rfl⟩

private theorem finalizer_total (members : Slice quorum.Member) (finalizers : Slice Bool)
    (subject : U64) (n f q shares faults : U32) (i : Usize) (current : Option Usize)
    (fit : finalizers.length = members.length) :
    ∃ out, quorum.honest_finalizer_loop members finalizers subject n f q shares faults i current = .ok out := by
  rw [quorum.honest_finalizer_loop]
  split
  next guard =>
    have hi : i.val < members.length := guard
    obtain ⟨m, em, _⟩ := output_of_spec (Slice.index_usize_spec members i guard)
    obtain ⟨share, es, _⟩ := output_of_spec (Slice.index_usize_spec finalizers i (by omega))
    obtain ⟨issued, _, ei, _, _⟩ := matching_sound m subject n q
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [em, es, ei, bind_ok]
    split
    · exact ⟨none, rfl⟩
    · by_cases hs : share = true ∧ m.faulty = false
      · simpa [hs, lift, ej] using finalizer_total members finalizers subject n f q _ _ j (some i) fit
      · simpa [hs, lift, ej] using finalizer_total members finalizers subject n f q _ _ j current fit
  next => split <;> try exact ⟨none, rfl⟩
          split <;> exact ⟨_, rfl⟩
termination_by members.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

private theorem notarizer_total (members : Slice quorum.Member) (member : quorum.Member)
    (subject : U64) (i : Usize) (fit : member.notarize_receipts.length = members.length) :
    ∃ out, quorum.honest_notarizer_loop members member subject i = .ok out := by
  rw [quorum.honest_notarizer_loop]
  split
  next guard =>
    have hi : i.val < members.length := guard
    obtain ⟨m, em, _⟩ := output_of_spec (Slice.index_usize_spec members i guard)
    obtain ⟨receipt, er, _⟩ := output_of_spec (alloc.vec.Vec.index_usize_spec member.notarize_receipts i (by omega))
    have er' : member.notarize_receipts.index (core.slice.index.SliceIndexUsizeSlice _) i = .ok receipt := er
    obtain ⟨j, ej, vj⟩ := output_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    cases bad : m.faulty
    case true => simpa [em, bad, ej] using notarizer_total members member subject j fit
    case false =>
      cases receipt with
      | none => simpa [em, bad, er', ej] using notarizer_total members member subject j fit
      | some share =>
        by_cases same : share.subject = subject <;>
          by_cases early : share.issued_at.val < member.notarization_at.val <;>
          simp [em, bad, er', ej, same, early] <;>
          exact notarizer_total members member subject j fit
  next => exact ⟨none, rfl⟩
termination_by members.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

theorem matching_witness_total (n : U32) (members : Slice quorum.Member) (finalizers : Slice Bool)
    (subject : U64) : ∃ out, quorum.matching_witness n members finalizers subject = .ok out := by
  unfold quorum.matching_witness
  split
  · exact ⟨none,rfl⟩
  rename_i nz
  simp only [lift, bind_ok]
  split <;> try exact ⟨none,rfl⟩
  rename_i membersFit
  split <;> try exact ⟨none,rfl⟩
  rename_i finalizersFit
  have ms : members.length = n.val := by scalar_tac
  have fs : finalizers.length = members.length := by scalar_tac
  obtain ⟨f,q,ef,eq,_,_⟩ := threshold_spec n (by scalar_tac)
  obtain ⟨selected, sel⟩ := finalizer_total members finalizers subject n f q 0#u32 0#u32 0#usize none fs
  cases selected with
  | none =>
    simp [ef, eq, sel, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some signer =>
    have fin := finalizer_sound members finalizers subject n f q 0#u32 0#u32 0#usize none signer
      fs (by simp) sel
    obtain ⟨m, _, em, _, _, _⟩ := fin
    obtain ⟨_, observed, _, obs, _⟩ := matching_sound m subject n q
    cases observed
    · simp [ef, eq, sel, core.option.Option.Insts.CoreOpsTry_traitTry.branch, em, obs]
    · obtain ⟨size, _⟩ := observation_bounds m subject n q obs
      obtain ⟨receipt, early⟩ := notarizer_total members m subject 0#usize (by omega)
      rcases receipt with _ | ⟨who, atView⟩ <;>
        simp [ef, eq, sel, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, em, obs, early]

end CommonwareSimplex.CertificateProof

open CommonwareSimplex.CertificateProof
namespace commonware_verification_simplex.formal.claims.proofs

theorem certified_quorum_exclusion.incompatible_pair (n : U32) (members : Slice quorum.Member)
    (left right : terms.Statement) (h : terms.incompatible left right = .ok true) :
    quorum.certified_pair n members left right = .ok false :=
  rejected_pair exclusionInst _ (exclusion_sound _ _ h) n members

theorem certified_quorum_exclusion_true : claim% certified_quorum_exclusion := by
  rintro ⟨n, members, left, right⟩
  obtain ⟨b, h⟩ := incompatible_total left right
  cases b
  · simp [certified_quorum_exclusion, h]
  · simp [certified_quorum_exclusion, h, certified_quorum_exclusion.incompatible_pair n members.deref left right h]

theorem finalization_has_matching_notarization_true : claim% finalization_has_matching_notarization := by
  rintro ⟨n, members, subject⟩
  by_cases nz : n = 0#u32
  · simp [finalization_has_matching_notarization, quorum.unmatched_finalization, nz]
  have hp : 0 < n.val := by scalar_tac
  obtain ⟨f, q, ef, eq, vf, vq⟩ := threshold_spec n hp
  have bound : f.val < q.val := by omega
  simp [finalization_has_matching_notarization, quorum.unmatched_finalization, nz, ef, eq, lift,
    unmatched_loop n members.deref subject f q 0#u32 0#u32 0#usize (by simp) bound]

end commonware_verification_simplex.formal.claims.proofs
