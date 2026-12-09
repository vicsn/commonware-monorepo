import CommonwareSimplex.Replay
import CommonwareVerification.Check

open Aeneas Aeneas.Std
open commonware_verification_simplex formal

namespace CommonwareSimplex.CertificateProof

private theorem output_of_spec {r : Result α} {P : α → Prop} (h : WP.spec r P) :
    ∃ x, r = .ok x ∧ P x := by
  cases r <;> simp_all

private theorem true_of_spec {r : Result Bool} (h : r ⦃ b => b = true ⦄) : r = .ok true := by
  obtain ⟨_, hr, rfl⟩ := output_of_spec h
  exact hr

private theorem symmetric_conflict (x y : statement.Statement)
    (h : statement.incompatible x y = .ok true) : statement.incompatible y x = .ok true := by
  cases x <;> cases y <;> simp_all [statement.incompatible] <;> omega

private theorem no_second (m : quorum_model.Member) (x y : statement.Statement)
    (h : statement.incompatible x y = .ok true) : quorum_model.second_issued m x y = .ok false := by
  cases hc : m.crash with
  | none =>
    cases x <;> cases y <;>
      simp_all [quorum_model.second_issued, statement.incompatible, quorum_model.reserve, hc,
        signing.Signing.new, signing.Signing.reserve_notarize, signing.Signing.can_notarize,
        signing.Signing.reserve_finalize, signing.Signing.reserve_nullify, signing.Decision.is_pending,
        signing.Decision.is_nullify, signing.Decision.is_finalize, core.option.Option.is_some]
  | some c =>
    have H := replay.crash_preserves_vote_discipline.holds c x y
    simp [replay.crash_preserves_vote_discipline, h] at H
    generalize he : replay.model.exposes_pair c x y = res at H
    cases res using Result.cases <;> simp_all [quorum_model.second_issued]

private theorem count_prior_total (atView : U64) (v : alloc.vec.Vec (Option quorum_model.NotarizeReceipt))
    (subject : U64) (count : U32) (i : Usize) :
    ∃ k, quorum_model.admitted_before_loop atView v subject count i = .ok k := by
  rw [quorum_model.admitted_before_loop]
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

theorem prior_total (m : quorum_model.Member) (s : U64) (size q : U32) :
    ∃ b, quorum_model.admitted_before m s size q = .ok b := by
  obtain ⟨count, eqn⟩ := count_prior_total m.notarization_at m.notarize_receipts s 0#u32 0#usize
  unfold quorum_model.admitted_before
  simp [lift, eqn]
  split_ifs <;> simp (disch := omega) [*] <;> omega

private theorem supports_total (member : quorum_model.Member) (query : quorum_model.Query)
    (safe : ∀ x y, query = .Exclusion x y → statement.incompatible x y = .ok true)
    (boundTerm : ∀ u v prior, query = .StableTerm u v prior → prior.val < u.val) :
    ∃ a b w, quorum_model.supports member query = .ok (a,b) ∧
      quorum_model.has_witness member query = .ok w ∧
      (a = true → b = true → member.faulty = false → w = true) := by
  cases query with
  | Exclusion x y =>
    have xy := safe x y rfl
    have yx := symmetric_conflict x y xy
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      cases ho : member.right_first <;>
      simp [quorum_model.supports, quorum_model.has_witness, hl, hr, hf, ho,
        no_second member x y xy, no_second member y x yx]
  | Handoff parent payload size q =>
    obtain ⟨b, eb⟩ := prior_total member payload size q
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      cases he : member.certified <;> cases hp : member.local_early_leader <;>
      by_cases hv : member.received_parent_view = parent <;> cases b <;>
      simp [quorum_model.supports, quorum_model.has_witness, hf, hl, hr, he, hp, hv,
        finality.handoff_parent, finality.explicit_parent_ready, eb, core.option.Option.is_some]
  | StableTerm u v prior =>
    have blocks := boundTerm u v prior rfl
    cases hf : member.faulty <;> cases hl : member.left <;> cases hr : member.right <;>
      by_cases hv : u = v <;> simp [quorum_model.supports, quorum_model.has_witness,
        hl, hr, hf, hv, finality.unhealed_nullify, blocks, signing.Signing.new,
        signing.Signing.reserve_nullify, signing.Signing.reserve_finalize, signing.Decision.is_finalize,
        signing.Decision.is_pending, signing.Decision.is_nullify, core.option.Option.is_some]
  | MatchingNotarization subject size q =>
    obtain ⟨prior, ep⟩ := prior_total member (member.observed.getD 0#u64) size q
    obtain ⟨witness, ew⟩ := prior_total member subject size q
    cases hn : member.observed with
    | none =>
      cases hf : member.faulty <;> cases hl : member.left <;>
        simp [quorum_model.supports, quorum_model.has_witness, hf, hl, hn]
    | some id =>
      simp [hn] at ep
      cases hf : member.faulty <;> cases hl : member.left <;> cases hc : member.certified <;>
        by_cases hs : id = subject <;> cases prior <;> cases witness <;>
        simp_all [quorum_model.supports, quorum_model.has_witness, slot_core.Slot.new,
          slot_core.Slot.update_certificate, slot_core.Slot.finalize_candidate,
          slot_core.Slot.has_unequivocated_proposal, signing.Signing.new,
          signing.Signing.reserve_finalize, signing.Decision.is_pending, core.option.Option.is_some] <;>
        simp_all [quorum_model.admitted_before]

private theorem increment (x : U64) (b : Bool) (h : x.val < U64.max) :
    ∃ y : U64, x + UScalar.cast_fromBool .U64 b = Result.ok y ∧ y.val = x.val + b.toNat := by
  have hb := UScalar.cast_fromBool_bound_eq .U64 b
  have hs := U64.add_spec (x := x) (y := UScalar.cast_fromBool .U64 b) (by omega)
  cases he : x + UScalar.cast_fromBool .U64 b <;> simp_all

private theorem counts_loop_spec (members : Slice quorum_model.Member)
    (query : quorum_model.Query)
    (safe : ∀ x y, query = .Exclusion x y → statement.incompatible x y = .ok true)
    (boundTerm : ∀ u v prior, query = .StableTerm u v prior → prior.val < u.val) (fit : members.val.length ≤ U64.max)
    (l r f : U64) (i : Usize) (hi : i.val ≤ members.val.length)
    (hl : l.val ≤ i.val) (hr : r.val ≤ i.val) (hf : f.val ≤ i.val)
    (overlap : l.val + r.val ≤ i.val + f.val) :
    ∃ o, quorum_model.counts_loop members query l r f i = .ok o ∧
      ∀ x y z, o = some (x, y, z) → x.val + y.val ≤ members.val.length + z.val := by
  rw [quorum_model.counts_loop]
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

private theorem counts_spec (members : Slice quorum_model.Member) (query : quorum_model.Query)
    (safe : ∀ x y, query = .Exclusion x y → statement.incompatible x y = .ok true)
    (boundTerm : ∀ u v prior, query = .StableTerm u v prior → prior.val < u.val) (fit : members.val.length ≤ U64.max) :
    ∃ o, quorum_model.counts members query = .ok o ∧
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

private theorem incompatible_total (left right : statement.Statement) :
    ∃ b, statement.incompatible left right = .ok b := by
  cases left <;> cases right <;> exact ⟨_, rfl⟩

end CommonwareSimplex.CertificateProof

open CommonwareSimplex.CertificateProof
namespace commonware_verification_simplex.formal.quorum

theorem certified_quorum_exclusion.rejected_query (n : U32) (members : Slice quorum_model.Member)
    (query : quorum_model.Query)
    (safe : ∀ x y, query = .Exclusion x y → statement.incompatible x y = .ok true)
    (boundTerm : ∀ u v prior, query = .StableTerm u v prior → prior.val < u.val) :
    quorum_model.certified_query n members query = .ok false := by
  unfold quorum_model.certified_query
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

theorem certified_quorum_exclusion.incompatible_pair (n : U32) (members : Slice quorum_model.Member)
    (left right : statement.Statement) (h : statement.incompatible left right = .ok true) :
    quorum_model.certified_pair n members left right = .ok false :=
  certified_quorum_exclusion.rejected_query n members (.Exclusion left right)
    (by rintro _ _ e; cases e; exact h) (by intros; contradiction)

theorem certified_quorum_exclusion.holds : claim% certified_quorum_exclusion := by
  intro n members left right
  obtain ⟨b, h⟩ := incompatible_total left right
  cases b
  · simp [certified_quorum_exclusion, h]
  · simp [certified_quorum_exclusion, h, certified_quorum_exclusion.incompatible_pair n members left right h]

theorem finalization_has_matching_notarization.holds : claim% finalization_has_matching_notarization := by
  intro n members subject
  unfold finalization_has_matching_notarization
  split
  · rfl
  rename_i nz
  apply true_of_spec
  step
  split
  · simp
  rename_i sizeEq
  have size : members.length = n.val := by scalar_tac
  obtain ⟨f, q, ef, eq, vf, vq⟩ := threshold_spec n (by scalar_tac)
  obtain ⟨o, hc, bound⟩ := counts_spec members (.MatchingNotarization subject n q) (by intros; contradiction) (by intros; contradiction) (by scalar_tac)
  cases o with
  | none => simp [ef, eq, hc]
  | some t =>
    obtain ⟨l, r, faulty⟩ := t
    have bound := bound l r faulty rfl
    simp [hc, ef, eq]
    step*
    scalar_tac

end commonware_verification_simplex.formal.quorum

#check_claims commonware_verification_simplex.formal.quorum
