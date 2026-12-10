module

public import Aeneas

/-! # Slice equality

Specs of slice `==` on bytes and on `u64`, from the Aeneas library's model of it. Checked;
nothing here is trusted. -/

@[expose] public section

namespace CommonwareVerification
open Aeneas Aeneas.Std Result

/-- Slice `==` on bytes decides equality. -/
theorem slice_eq_u8.spec (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b ?_)
  · intro r hr; simpa using hr
  · intro x y; simp [liftFun2]

/-- Slice `==` on `u64` decides equality. -/
theorem slice_eq_u64.spec (a b : Slice Std.U64) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b ?_)
  · intro r hr; simpa using hr
  · intro x y; simp [liftFun2]

/-- Slice `==` on bytes returns whether the slices are equal. -/
theorem slice_eq_u8_ok (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h := slice_eq_u8.spec a b
  cases hm : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b <;> rw [hm] at h <;>
    simp_all
  rename_i r; cases r <;> simp_all

/-- Slice `==` on `u64` returns whether the slices are equal. -/
theorem slice_eq_u64_ok (a b : Slice Std.U64) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a b = ok (decide (a = b)) := by
  have h := slice_eq_u64.spec a b
  cases hm : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a b <;> rw [hm] at h <;>
    simp_all
  rename_i r; cases r <;> simp_all

end CommonwareVerification
