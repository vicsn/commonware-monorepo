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
open claims.terms model harness
attribute [local step] order_spec vec_clone_spec visit_spec chains_spec values_spec

theorem chain_visits_true (head : Std.U64) (chain : alloc.vec.Vec Std.U64) :
    claims.chain_visits head chain ⦃ r => r = true ⦄ := by
  unfold claims.chain_visits
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : r = false := by simpa using h
    simpa [deref_val] using r_post this
  step*
  · simp only [back_post, expected_post, orderM, deref_val]; simp; omega
  · step with same_values_spec
    · simp only [deref_val, walked_post, back1_post, back_post, expected_post, v_post]
    · simp only [b1_post, ite_true]
      step*
      step with same_values_spec
      all_goals (try simp only [deref_val, v1_post, expected_post, c_post])
      all_goals simp_all






theorem update_replaces_true (head : Std.U64) (chain : alloc.vec.Vec Std.U64) (steps : Std.Usize)
    (new : Std.U64) :
    claims.update_replaces head chain steps new ⦃ r => r = true ⦄ := by
  unfold claims.update_replaces
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : r = false := by simpa using h
    simpa [deref_val] using r_post this
  split
  · simp
  rename_i h0
  step as ⟨i1, i1_post⟩
  split
  · simp
  rename_i hle
  step with order_spec as ⟨expected, expected_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨elem, back, elem_post, back_post⟩
  case hbound =>
    simp only [deref_val] at expected_post; simp [expected_post, orderM]; scalar_tac
  step with updated_spec as ⟨o, ov, h1, ho, heq⟩
  subst ho
  step with values_spec as ⟨v, v_post⟩
  · have := congrArg List.length heq
    simp [orderM] at this
    scalar_tac
  apply same_values_spec
  simp only [deref_val] at expected_post
  simp [v_post, heq, back_post, expected_post, i2_post]

theorem insert_appends_true (head : Std.U64) (chain : alloc.vec.Vec Std.U64) (new : Std.U64) :
    claims.insert_appends head chain new ⦃ r => r = true ⦄ := by
  unfold claims.insert_appends
  step with too_long_spec
  split
  · simp
  rename_i h
  have hf : chain.val.length + 2 ≤ Usize.max := by
    have : r = false := by simpa using h
    simpa [deref_val] using r_post this
  step with order_spec as ⟨expected, expected_post⟩
  step as ⟨expected1, expected1_post⟩
  · simp only [deref_val] at expected_post; simp [expected_post, orderM]; scalar_tac
  step with appended_spec as ⟨o, ov, ho, hov⟩
  subst ho
  step with values_spec as ⟨v, v_post⟩
  apply same_values_spec
  simp [deref_val, v_post, hov, expected1_post, expected_post, orderM]

end commonware_verification_qmdb.index_formal


