import CommonwareSimplex.Quorum
import CommonwareVerification.Check

/-! # Stable terms and handoff finality

Proves `stable_term_finalize_heals`, `stable_cover_exclusion`, `handoff_finality_requires_parent`, `handoff_finality_has_anchored_signer` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std
open commonware_verification_simplex formal formal.claims formal.environment.model CommonwareSimplex.CertificateProof
namespace commonware_verification_simplex.formal.claims.proofs

theorem stable_term_finalize_heals_true : claim% stable_term_finalize_heals := by
  rintro ⟨termStart, view, highest, before, after⟩
  unfold stable_term_finalize_heals
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [blocking_timeout_some termStart view before highest (by scalar_tac) (by scalar_tac) (by scalar_tac)]
  simp [blocking_timeout_healed termStart view after highest (by scalar_tac) (by scalar_tac),
    core.option.Option.is_some, core.option.Option.is_none]

private theorem frontier_stays (n : U32) (start u hi prior : U64) (history : Slice stable_term.Candidate)
    (i : Usize) (start_le : start.val ≤ u.val) (h : prior.val < u.val) :
    stable_term.frontier_loop n start u hi history prior i = .ok prior := by
  rw [stable_term.frontier_loop]
  split
  next guard =>
    have hg : i.val < history.val.length := guard
    have read := Slice.index_usize_spec history i hg
    obtain ⟨r, er, _⟩ : ∃ r, history.index_usize i = .ok r ∧ r = history.val[i.val] := by
      cases he : history.index_usize i <;> simp_all
    have skip : stable_term.advance n start u hi prior r = .ok prior := by
      by_cases admissible : u.val ≤ r.view.val
      · have noPair := claims.proofs.certified_quorum_exclusion.rejected_query n r.members.deref
          (.StableTerm start u r.view prior) (by intros; contradiction)
          (by rintro _ _ _ _ e; cases e; exact ⟨start_le, admissible, h⟩)
        simp [stable_term.advance, noPair]
      · simp [stable_term.advance, show r.view.val < u.val by omega]
    have hs := Usize.add_spec (x := i) (y := 1#usize) (by have := Slice.length_ineq history; scalar_tac)
    obtain ⟨j, ej, vj⟩ : ∃ j : Usize, i + 1#usize = Result.ok j ∧ j.val = i.val + 1 := by
      cases he : i + 1#usize <;> simp_all
    simpa [er, skip, ej] using frontier_stays n start u hi prior history j start_le h
  next => rfl
termination_by history.val.length - i.val
decreasing_by omega

theorem stable_cover_exclusion_true : claim% stable_cover_exclusion := by
  rintro ⟨n, start, u, hi, history⟩
  simp only [stable_cover_exclusion]
  split <;> try rfl
  rename_i pos
  have lt : (core.num.U64.saturating_sub u 1#u64).val < u.val := by
    change (BitVec.ofNat 64 (max 0 (u.val - 1))).toNat < u.val
    simp only [BitVec.toNat_ofNat, Nat.zero_le, max_eq_right]
    have := Nat.mod_le (u.val - 1) (2^64)
    scalar_tac
  simp [stable_term.frontier, lift]
  intro start_le _
  simp [frontier_stays n start u hi _ history.deref _ start_le lt, lt]

private theorem available_total (p : U64) (n : U32) (r : quorum.Member) (v : U64)
    (e : Bool) (t payload : U64) : ∃ b, stable_term.parent_available p n r v e t payload = .ok b := by
  by_cases nz : n = 0#u32
  · cases e <;> simp [stable_term.parent_available, nz]
  · obtain ⟨f, q, ef, eq, _, _⟩ := threshold_spec n (by scalar_tac)
    obtain ⟨b, eb⟩ := prior_total r payload n q
    cases e <;> simp [stable_term.parent_available, nz, ef, eq, eb] <;> split_ifs <;> simp_all

theorem handoff_finality_requires_parent_true : claim% handoff_finality_requires_parent := by
  rintro ⟨previous, parent, leader, voted, n, r, pv, explicit, attempt, preferred, payload, valid⟩
  obtain ⟨b, hb⟩ := available_total previous n r pv explicit attempt payload
  cases leader <;> cases voted <;> cases preferred <;> cases valid <;>
    by_cases h : previous = parent <;>
    simp [handoff_finality_requires_parent, finality.required_parent, finality.explicit_parent_ready,
      handoff_finality_requires_parent.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,
      handoff_finality_requires_parent.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      core.option.Option.is_some, finality.matches_parent_payload, hb, h] <;>
    try subst parent <;> simp_all

theorem handoff_finality_has_anchored_signer_true : claim% handoff_finality_has_anchored_signer := by
  rintro ⟨n, members, parent, payload⟩
  by_cases nz : n = 0#u32
  · simp [handoff_finality_has_anchored_signer, nz]
  · obtain ⟨f,q,ef,eq,_,_⟩ := threshold_spec n (by scalar_tac)
    have bound := claims.proofs.certified_quorum_exclusion.rejected_query n members.deref (.Handoff parent payload n q)
      (by intros; contradiction) (by intros; contradiction)
    simp [handoff_finality_has_anchored_signer, nz, ef, eq, bound]

end commonware_verification_simplex.formal.claims.proofs
