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
  have hs : termStart.val ≤ highest.val := by scalar_tac
  have hv : highest.val < view.val := by scalar_tac
  have hbefore : before.val < highest.val := by scalar_tac
  have hafter : highest.val ≤ after.val := by scalar_tac
  have hb := after_frontier_val before view (by omega)
  have ha := after_frontier_val after view (by scalar_tac)
  have before_in : before.val + 1 ≤ highest.val := by omega
  have after_out : ¬ after.val + 1 ≤ highest.val := by omega
  have after_start : ¬ after.val + 1 < termStart.val := by omega
  have before_nonempty : ¬ view.val ≤ before.val + 1 := by omega
  have term_nonempty : ¬ view.val ≤ termStart.val := by omega
  by_cases use_term : before.val + 1 < termStart.val <;>
    by_cases after_empty : view.val ≤ after.val + 1 <;>
    simp [finality.blocking_nullify_start, lift, hb, ha, hs, hv, before_in, after_out,
      after_start, before_nonempty, term_nonempty, use_term, after_empty]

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
      · have noPair := stable_rejected n r.members.deref start u r.view prior start_le admissible h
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

private theorem available_view (previous : U64) (n : U32) (r : quorum.Member)
    (received : U64) (explicit : Bool) (attempt payload : U64)
    (run : stable_term.parent_available previous n r received explicit attempt payload = .ok true) :
    received = previous := by
  by_contra wrong
  cases explicit <;> simp [stable_term.parent_available, wrong] at run

theorem handoff_finality_requires_parent_true : claim% handoff_finality_requires_parent := by
  rintro ⟨previous, parent, leader, voted, n, r, pv, explicit, attempt, preferred, child, payload, valid⟩
  obtain ⟨b, hb⟩ := available_total previous n r pv explicit attempt payload
  have view : b = true → pv = previous := by intro h; subst b; exact available_view _ _ _ _ _ _ _ hb
  by_cases hp : previous = parent
  · subst parent
    rcases preferred with _ | ⟨preferredView, preferredPayload⟩ <;>
      cases leader <;> cases voted <;> cases valid <;> cases b <;>
      simp [handoff_finality_requires_parent, parent_span.captured_parent_valid, hb, view,
        parent_span.matches_preferred, finality.matches_parent_payload, finality.required_parent,
        finality.explicit_parent_ready,
        handoff_finality_requires_parent.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,
        handoff_finality_requires_parent.closure_1.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,
        handoff_finality_requires_parent.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        slot_core.Slot.new, slot_core.Slot.update_certificate, slot_core.Slot.replay_notarize,
        slot_core.Slot.try_record_verified, slot_core.Slot.finalize_candidate,
        slot_core.Slot.has_unequivocated_proposal, slot_core.Slot.impl.proposal,
        slot_core.Slot.impl.status, signing.Signing.new, signing.Signing.replay_notarize,
        signing.Signing.reserve_finalize, signing.Decision.is_pending, core.option.Option.is_some,
        core.option.Option.as_ref, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.PartialEq.ne.trait_default] <;>
      (try split_ifs) <;> simp_all
  · simp [handoff_finality_requires_parent, hp]

theorem handoff_finality_has_anchored_signer_true : claim% handoff_finality_has_anchored_signer := by
  rintro ⟨n, members, parent, payload⟩
  by_cases nz : n = 0#u32
  · simp [handoff_finality_has_anchored_signer, nz]
  · obtain ⟨f,q,ef,eq,_,_⟩ := threshold_spec n (by scalar_tac)
    have bound := unanchored_rejected n members.deref parent payload n q
    simp [handoff_finality_has_anchored_signer, nz, ef, eq, bound]

end commonware_verification_simplex.formal.claims.proofs
