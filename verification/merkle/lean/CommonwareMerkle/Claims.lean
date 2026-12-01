module

public import CommonwareMerkle.Gen.Specs
public import CommonwareMerkle.Root

/-! # The Rust claims hold

Discharges the contracts that hax generates from `claims` in
`verification/merkle/src/lib.rs`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.element_spec

variable {N D : Type _} {H : element.Nodes N D} {E : core.cmp.PartialEq D D} {nodes : N}

theorem completeness_true (law : Lawful H E nodes) (p : Std.U64) (height : Std.U32)
    (start : Std.U64) (elements : Slice (alloc.vec.Vec Std.U8)) (index : Std.U64) :
    completeness H E nodes p height start elements index ⦃ r => r = true ⦄ := by
  unfold completeness
  step*
  all_goals
    obtain ⟨hh, fits⟩ := b_post.mp ‹_›
    have hl := cast_len_u64 elements
    have hidx : index.val < 2 ^ height.val := by
      rw [← i_post]; exact Nat.lt_of_not_le ‹¬index ≥ i›
    have hloc : start.val + index.val < elements.length := by omega
  · have := slice_length_le_u64 elements; scalar_tac
  · rw [i2_post, cast_usize_val elements i1 (by scalar_tac)]; scalar_tac
  all_goals
    have hi2 : i2.val = start.val + index.val := by
      rw [i2_post, cast_usize_val elements i1 (by scalar_tac)]; scalar_tac
    have hv : v.deref = elemAt elements.val (start.val + index.val) := by
      rw [v_post]; simp [elemAt, hi2, List.getD_eq_getElem?_getD, hloc]
    have hp : path.deref.val = pathN law elements.val p height.val start.val index.val := by
      simp [alloc.vec.Vec.deref, path_post]
    have honest := reconN_honest law elements.val height.val p start.val index.val [] [] hidx
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at honest
    have hplen : path.deref.length = height.val := by
      simp [hp, pathN_length]
    have accept := (r_post peak).mpr ⟨hh, by scalar_tac, by scalar_tac, by
      rw [show i1.val - start.val = index.val by scalar_tac, hv, hp, hplen]
      simpa [peak_post] using honest⟩
  · have : digest = peak := by
      rename_i hr
      rw [hr] at accept; simpa using accept
    rw [law.eq_ok]; simp [this]
  · rename_i hr
    rw [hr] at accept; simp at accept

attribute [local step] eq.spec in
theorem binding_true (law : Lawful H E nodes) (p : Std.U64) (height : Std.U32)
    (start location : Std.U64) (a : Slice Std.U8) (pa : Slice D) (b : Slice Std.U8)
    (pb : Slice D) :
    binding H E nodes p height start location a pa b pb ⦃ r => r = true ⦄ := by
  unfold binding
  step*

attribute [local step] eq.spec in
theorem root_binding_true (law : Lawful H E nodes) (location : Std.U64) (a : Slice Std.U8)
    (na : Std.U64) (ia : Std.Usize) (da : Slice D) (b : Slice Std.U8) (nb : Std.U64)
    (ib : Std.Usize) (db : Slice D) :
    root_binding H E nodes location a na ia da b nb ib db ⦃ r => r = true ⦄ := by
  unfold root_binding
  step*

attribute [local step] eq.spec root_binding_true completeness_true binding_true in
/-- `claims` returns `true`: each claim it runs does. -/
theorem claims_true (law : Lawful H E nodes) (elements : Slice (alloc.vec.Vec Std.U8))
    (position : Std.U64) (height : Std.U32) (start location : Std.U64) (hn : Std.U64)
    (hi : Std.Usize) (hd : Slice D) (e : Slice Std.U8) (n : Std.U64) (i : Std.Usize)
    (d : Slice D) :
    claims H E nodes elements position height start location hn hi hd e n i d
      ⦃ r => r = true ⦄ := by
  have hl := cast_len_u64 elements
  unfold claims
  step*
  all_goals try (rw [i2_post, cast_usize_val elements location (by scalar_tac)]; scalar_tac)
  all_goals try (split <;> step*)
  all_goals try (split <;> step*)

end commonware_verification_merkle.element_spec
