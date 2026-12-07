module
public import CommonwareReedSolomon.Algebra
public import Mathlib.Algebra.Field.Defs

/-! # GF(2^16) as a Mathlib field

`GF` wraps the Cantor coordinates of an element, with XOR as addition and `gmul` as product, and
is a `Field`. No claim depends on this file: it is for later layers that need Mathlib's algebra
over the field. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
@[expose] public section

/-- An element of GF(2^16), by its Cantor coordinates. -/
@[ext] structure GF where
  /-- The coordinates in the Cantor basis: bit `i` is the coefficient of basis element `i`. -/
  val : Nat
  lt : val < 65536

namespace GF

instance : Zero GF := ⟨⟨0, by decide⟩⟩
instance : One GF := ⟨⟨1, by decide⟩⟩
instance : Add GF := ⟨fun a b => ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 16) a.lt b.lt⟩⟩
instance : Neg GF := ⟨fun a => a⟩
instance : Mul GF := ⟨fun a b => ⟨gmul a.val b.val, gmul_lt _ _⟩⟩

/-- The inverse of an element, and zero for zero. -/
noncomputable def inv (a : GF) : GF :=
  if h : a.val = 0 then 0
  else ⟨Classical.choose (exists_inverse a.val h a.lt),
    (Classical.choose_spec (exists_inverse a.val h a.lt)).1⟩

noncomputable instance : Inv GF := ⟨inv⟩

@[simp] theorem val_zero : (0 : GF).val = 0 := rfl
@[simp] theorem val_one : (1 : GF).val = 1 := rfl
@[simp] theorem val_add (a b : GF) : (a + b).val = a.val ^^^ b.val := rfl
@[simp] theorem val_neg (a : GF) : (-a).val = a.val := rfl
@[simp] theorem val_mul (a b : GF) : (a * b).val = gmul a.val b.val := rfl

theorem mul_inv (a : GF) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  have h0 : a.val ≠ 0 := fun e => h (GF.ext e)
  apply GF.ext
  show gmul a.val (inv a).val = 1
  unfold inv
  simp only [h0, ↓reduceDIte]
  exact (Classical.choose_spec (exists_inverse a.val h0 a.lt)).2

noncomputable instance : Field GF where
  add_assoc a b c := GF.ext (Nat.xor_assoc _ _ _)
  zero_add a := GF.ext (Nat.zero_xor _)
  add_zero a := GF.ext (Nat.xor_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := GF.ext (Nat.xor_self _)
  add_comm a b := GF.ext (Nat.xor_comm _ _)
  left_distrib a b c := GF.ext (gmul_xor_right _ _ _)
  right_distrib a b c := GF.ext (gmul_xor_left _ _ _)
  zero_mul a := GF.ext (gmul_zero_left _)
  mul_zero a := GF.ext (gmul_zero_right _)
  mul_assoc a b c := GF.ext (gmul_assoc _ _ _)
  one_mul a := GF.ext (one_gmul _ a.lt)
  mul_one a := GF.ext (gmul_one _ a.lt)
  mul_comm a b := GF.ext (gmul_comm _ _)
  exists_pair_ne := ⟨0, 1, fun h => absurd (congrArg GF.val h) (by decide)⟩
  mul_inv_cancel := mul_inv
  inv_zero := by
    show inv 0 = 0
    unfold inv
    simp
  nnqsmul := _
  qsmul := _

end GF

end
end commonware_verification_reed_solomon.gf
