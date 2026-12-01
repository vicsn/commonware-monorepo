module

public import CommonwareMerkle.Gen.Specs
public import CommonwareMerkle.Peak

/-! # The Rust claims hold

Discharges the contracts that hax generates from `completeness` and `soundness` in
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
    obtain ⟨hh, hlen, hstart⟩ := b_post.mp ‹_›
    have hl := cast_len_u64 elements
    have hidx : index.val < elements.length := by scalar_tac
  · scalar_tac
  · rw [i3_post, cast_usize_val elements index hidx]; exact hidx
  all_goals
    have hi3 : i3.val = index.val := by rw [i3_post, cast_usize_val elements index hidx]
    have hv : v.deref = elemAt elements.val (0 + index.val) := by
      rw [v_post]; simp [elemAt, hi3, List.getD_eq_getElem?_getD, hidx]
    have hp : path.deref.val = pathN law elements.val p height.val 0 index.val := by
      simp [alloc.vec.Vec.deref, path_post]
    have honest := reconN_honest law elements.val height.val p 0 index.val [] []
      (by rw [← hlen]; exact hidx)
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at honest
    have hplen : path.deref.length = height.val := by
      simp [hp, pathN_length]
    have accept := (r_post peak).mpr ⟨hh, by scalar_tac, by scalar_tac, by
      rw [show i2.val - start.val = index.val by scalar_tac, hv, hp, hplen]
      simpa [peak_post] using honest⟩
  · have : digest = peak := by
      rename_i hr
      rw [hr] at accept; simpa using accept
    rw [law.eq_ok]; simp [this]
  · rename_i hr
    rw [hr] at accept; simp at accept

theorem soundness_true (law : Lawful H E nodes) (ideal : Ideal H nodes) (p : Std.U64)
    (height : Std.U32) (start : Std.U64) (elements : Slice (alloc.vec.Vec Std.U8))
    (location : Std.U64) (element : Slice Std.U8) (path : Slice D) :
    soundness H E nodes p height start elements location element path ⦃ r => r = true ⦄ := by
  unfold soundness
  step*
  rename_i hr
  rw [law.eq_ok]
  by_cases same : digest = peak
  · obtain ⟨hh, hlen, hstart⟩ := b_post.mp ‹_›
    obtain ⟨_, le, lt, accepted⟩ := (r_post digest).mp hr
    subst same
    rw [peak_post] at accepted
    have honest := reconN_sound law ideal elements.val element path.val height.val p 0
      (location.val - start.val) 0 path.length lt accepted
    have hl := cast_len_u64 elements
    simp only [decide_true, ↓reduceIte, Std.WP.spec_ok]
    step*
    all_goals first
      | scalar_tac
      | (rw [‹i3 = _›, cast_usize_val elements i (by scalar_tac)]; scalar_tac)
      | skip
    have lt' : i.val < elements.length := by scalar_tac
    have hi3 : i3.val = i.val := by rw [i3_post, cast_usize_val elements i lt']
    have : v.deref = element := by
      rw [honest, v_post, ← i_post]
      simp [elemAt, hi3, List.getD_eq_getElem?_getD, lt']
    rw [this]
    exact bytes_eq_refl element
  · simp [same]

end commonware_verification_merkle.element_spec
