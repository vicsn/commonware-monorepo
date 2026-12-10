module

public import CommonwareQmdb.IndexValues
public import CommonwareQmdb.IndexCursor

/-! # The claims about a translated key's chain

Proves `chain_visits`, `update_replaces` and `insert_appends` of `storage/src/index/formal/claims.rs`
from the specs in `IndexCursor.lean` and `IndexValues.lean`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedTactic false

namespace commonware_verification_qmdb.index_formal
open claims.terms environment.harness
attribute [local step] vec_clone_spec visit_spec values_spec

universe u
variable {M : Type u} (TI : chain.Tally M) (CI : core.marker.Copy M) (env : M)

theorem chain_visits_true (input : claims.inputs.Chain) :
    claims.chain_visits TI CI env input ⦃ r => r = true ⦄ := by
  obtain ⟨head, chain⟩ := input
  unfold claims.chain_visits
  dsimp only
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : b = false := by simpa using h
    simpa [deref_val] using b_post this
  step with vec_clone_spec as ⟨cl, cl_post⟩
  step with values_spec as ⟨expected, expected_post0⟩
  · simp [chainsList, cl_post]; omega
  have expected_post : expected.val = orderM head chain.deref.val := by
    rw [expected_post0, chainsList, cl_post, deref_val]
  step with visit_spec as ⟨walked, walked_post⟩
  step with vec_clone_spec as ⟨back, back_post⟩
  step as ⟨back1, back1_post⟩
  · simp [back_post, expected_post, orderM]; omega
  have hlen : expected.len > 0#usize := by
    simp only [gt_iff_lt]; scalar_tac_preprocess; simp [alloc.vec.Vec.len, expected_post, orderM]
  simp only [hlen, ↓reduceIte]
  have hix : expected.index_usize 0#usize = ok head := by
    unfold alloc.vec.Vec.index_usize; simp [expected_post, orderM]
  rw [hix]
  simp only [bind_tc_eq, bind_ok, ite_true]
  apply same_values_spec
  simp [deref_val, walked_post, back1_post, back_post, expected_post, cl_post]

theorem update_replaces_true (input : claims.inputs.UpdateReplaces) :
    claims.update_replaces TI CI env input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨head, chain⟩, steps, new⟩ := input
  unfold claims.update_replaces
  dsimp only
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : b = false := by simpa using h
    simpa [deref_val] using b_post this
  split
  · simp
  rename_i h0
  step as ⟨i1, i1_post⟩
  split
  · simp
  rename_i hle
  step with vec_clone_spec as ⟨cl, cl_post⟩
  step with values_spec as ⟨expected, expected_post0⟩
  · simp [chainsList, cl_post]; omega
  have expected_post : expected.val = orderM head chain.deref.val := by
    rw [expected_post0, chainsList, cl_post, deref_val]
  step as ⟨i2, i2_post⟩
  step as ⟨elem, back, elem_post, back_post⟩
  case hbound =>
    try simp only [deref_val] at expected_post
    simp [expected_post, orderM]; scalar_tac
  step with updated_spec as ⟨o, ov, h1, ho, heq⟩
  subst ho
  step with values_spec as ⟨v, v_post⟩
  · have := congrArg List.length heq
    simp [orderM] at this
    scalar_tac
  apply same_values_spec
  try simp only [deref_val] at expected_post
  simp [v_post, heq, back_post, expected_post, i2_post, cl_post]

theorem insert_appends_true (hadd : ∀ m, ∃ v, TI.item_added m = ok v)
    (input : claims.inputs.InsertAppends) :
    claims.insert_appends TI CI env input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨head, chain⟩, new⟩ := input
  unfold claims.insert_appends
  dsimp only
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : b = false := by simpa using h
    simpa [deref_val] using b_post this
  step with vec_clone_spec as ⟨cl, cl_post⟩
  step with values_spec as ⟨expected, expected_post0⟩
  · simp [chainsList, cl_post]; omega
  have expected_post : expected.val = orderM head chain.deref.val := by
    rw [expected_post0, chainsList, cl_post, deref_val]
  step as ⟨expected1, expected1_post⟩
  · simp [expected_post, orderM]; scalar_tac
  step with appended_spec as ⟨o, ov, ho, hov⟩
  subst ho
  step with values_spec as ⟨v, v_post⟩
  apply same_values_spec
  simp [deref_val, v_post, hov, expected1_post, expected_post, orderM, cl_post]

end commonware_verification_qmdb.index_formal


