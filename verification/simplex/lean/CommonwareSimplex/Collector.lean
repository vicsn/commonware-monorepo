import CommonwareSimplex.Gen.Funs
import CommonwareVerification.Check

/-! # Scheduled certificate collection

Proves `conditional_collector_progress` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std
open commonware_verification_simplex formal formal.claims formal.environment formal.environment.model

namespace commonware_verification_simplex.formal.claims.proofs

private theorem sat_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min (UScalar.max .Usize) (a.val + b.val) := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add UScalar.val
  simp only [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  refine Nat.lt_of_le_of_lt (Nat.min_le_left ..) ?_
  rw [UScalar.max]
  have := UScalar.zero_in_cbounds (ty := .Usize)
  omega

private theorem sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.Usize.saturating_sub UScalar.saturating_sub UScalar.val
  simp only [BitVec.toNat_ofNat, Nat.zero_le, max_eq_right]
  apply Nat.mod_eq_of_lt
  have := a.bv.isLt
  omega

private theorem has_quorum_eq (quorum verified additional : Usize) :
    collector_rules.has_quorum quorum verified additional =
      .ok (decide (quorum.val ≤ verified.val + additional.val)) := by
  simp only [collector_rules.has_quorum, lift, bind_ok, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change quorum.val ≤ (core.num.Usize.saturating_add verified additional).val ↔ _
  rw [sat_add_val, Nat.le_min]
  have : quorum.val ≤ UScalar.max .Usize := by scalar_tac
  simp [this]

private theorem inc (x : Usize) (h : x.val < Usize.max) :
    ∃ y : Usize, x + 1#usize = Result.ok y ∧ y.val = x.val + 1 := by
  have hs := Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac)
  cases he : x + 1#usize <;> simp_all

private theorem count_deliveries (rows : Slice collector.Delivery) (v p valid i : Usize)
    (hv : v.val + p.val ≤ i.val) (hp : valid.val ≤ p.val) :
    ∃ a b c, collector.collect_loop rows v p valid i = .ok (a,b,c) ∧ c.val ≤ b.val := by
  rw [collector.collect_loop]
  split
  next guard =>
    have hi : i.val < rows.val.length := guard
    have hsize := Slice.length_ineq rows
    have read := Slice.index_usize_spec rows i hi
    obtain ⟨r, er, _⟩ : ∃ r, rows.index_usize i = .ok r ∧ r = rows.val[i.val] := by
      cases he : rows.index_usize i <;> simp_all
    obtain ⟨j, ej, vj⟩ := inc i (by omega)
    obtain ⟨v', ev, vv⟩ := inc v (by omega)
    obtain ⟨p', ep, vp⟩ := inc p (by omega)
    obtain ⟨c', ec, vc⟩ := inc valid (by omega)
    cases r <;> simp [er,ej,ev,ep,ec] <;>
      apply count_deliveries rows <;> omega
  next => exact ⟨v,p,valid,rfl,hp⟩
termination_by rows.val.length - i.val
decreasing_by all_goals omega

open collector.attempt in
private theorem attempt_returns_certificate
    (quorum verified pending valid : Usize) (known batchable optimistic : Bool)
    (hvalid : valid.val ≤ pending.val)
    (hknown : known = true ∨ quorum.val ≤ verified.val)
    (hquorum : quorum.val ≤ verified.val + valid.val) :
    collector.attempt quorum verified pending valid known batchable optimistic = .ok (some ()) := by
  cases known <;> cases batchable <;> cases optimistic <;>
    simp [collector.attempt,
      collector_rules.ready_to_construct, collector_rules.prepare_pending, collector_rules.construct,
      has_quorum_eq,
      closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,
      closure_1.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizePairUsizeUsize.call_once,
      closure_2.Insts.CoreOpsFunctionFnOncePairShared0UsizeShared1PairUsizeUsizePairUsizeUsize.call_once,
      closure_3.Insts.CoreOpsFunctionFnOnceTupleBoolPairUsizeUsizeShared1UsizeResultCertificatePairUsizeTuple.call_once,
      closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0UsizeUsize.call_once,
      closure_5.Insts.CoreOpsFunctionFnOncePairUsizeUsizeCertificate.call_once] <;>
    (try split_ifs) <;> simp_all <;>
    (try (split_ifs <;> simp_all))
  all_goals omega

theorem conditional_collector_progress_true : claim% conditional_collector_progress := by
  rintro ⟨quorum, rows, known, batchable, optimistic⟩
  obtain ⟨v,p,c,he,hc⟩ := count_deliveries rows.deref 0#usize 0#usize 0#usize 0#usize (by simp) (by simp)
  cases known <;>
    simp [conditional_collector_progress, collector.collect, he, lift, sat_sub_val] <;>
    (repeat' intro)
  all_goals
    rw [attempt_returns_certificate _ _ _ _ _ _ _ hc
      (by first | exact Or.inl rfl | exact Or.inr (by omega)) (by omega)]
    simp

end commonware_verification_simplex.formal.claims.proofs
