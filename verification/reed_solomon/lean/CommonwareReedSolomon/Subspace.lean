module
public import CommonwareReedSolomon.Algebra
public import CommonwareReedSolomon.Scalar

/-! # Subspace polynomials

`W_m(x)` is the product of `x + u` over the span of the first `m` elements of the Cantor basis,
which is `0..2^m` in Cantor coordinates. This file proves `W_m(x) = x >> m` and the claim
`subspace_polynomial_is_shift`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.subspace
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
@[expose] public section

/-- The subspace polynomial `W_m` at `x`. -/
def W (m x : Nat) : Nat := gprod (fun u => x ^^^ u) (2 ^ m)

theorem W_lt (m x : Nat) : W m x < 65536 := gprod_lt _ _

/-- `W_(m+1)(x) = W_m(x) W_m(x + b_m)`: the span splits into two cosets. -/
theorem W_succ (m x : Nat) : W (m + 1) x = gmul (W m x) (W m (x ^^^ 2 ^ m)) := by
  unfold W
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by omega, gprod_add]
  congr 1
  apply gprod_congr
  intro u hu
  have := xor_disjoint u 1 m hu
  rw [Nat.mul_one] at this
  rw [← this, Nat.xor_comm u, Nat.xor_assoc]

/-- The subspace polynomial is a shift of Cantor coordinates. -/
theorem W_eq_shift (m : Nat) (hm : m ≤ 16) : ∀ x < 65536, W m x = x >>> m := by
  induction m with
  | zero =>
    intro x hx
    show gmul 1 (x ^^^ 0) = x
    rw [Nat.xor_zero, one_gmul x hx]
  | succ m ih =>
    intro x hx
    have hp : 2 ^ m < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt : x >>> m < 65536 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    rw [W_succ, ih (by omega) x hx, ih (by omega) _ (Nat.xor_lt_two_pow (n := 16) hx hp),
      Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow (2 ^ m) m,
      Nat.div_self (by positivity), gmul_xor_one _ hlt, ← Nat.shiftRight_add]

theorem subspace_polynomial_loop.spec (x : Std.U16) (exp log : Table) (size : Std.Usize)
    (value : Std.U16) (u : Std.Usize) (h : TableSpec exp log) (hu : u.val ≤ size.val)
    (hs : size.val ≤ 65536) (hv : value.val = gprod (fun u => x.val ^^^ u) u.val) :
    formal.environment.model.reference.subspace_polynomial_loop x exp log size value u ⦃ r =>
      r.val = gprod (fun u => x.val ^^^ u) size.val ⦄ := by
  unfold formal.environment.model.reference.subspace_polynomial_loop
  split
  · step as ⟨i, i_post⟩
    step as ⟨factor, factor_post⟩
    have hi : i.val = u.val := by
      rw [i_post, UScalar.cast_val_eq]
      change _ % 2 ^ 16 = _
      simp only [Nat.reducePow]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have hmul : (if factor = 0#u16 then RustM.ok 0#u16 else do
          let i1 ← lift (UScalar.cast .Usize factor)
          let i2 ← Array.index_usize log i1
          engine.field.mul value i2 exp log) ⦃ r => r.val = gmul value.val factor.val ⦄ := by
      split
      · rename_i hb
        subst hb
        simp [gmul_zero_right]
      · rename_i hb
        have hb0 : factor.val ≠ 0 := fun e => hb (UScalar.eq_of_val_eq (by simpa using e))
        step as ⟨i1, i1_post⟩
        step as ⟨i2, i2_post⟩
        step as ⟨r, r_post⟩
        have h1 : i2.val = get log factor.val := by
          rw [i2_post, get_index _ _ (by scalar_tac), i1_post, U16.cast_Usize_val_eq]
        rw [r_post, h1, fmul_log exp log h _ _ hb0 (u16_lt factor)]
    step with hmul as ⟨value1, value1_post⟩
    step as ⟨u1, u1_post⟩
    step with subspace_polynomial_loop.spec x exp log size value1 u1 h (by scalar_tac) hs (by
      rw [u1_post, gprod, value1_post, hv, factor_post, UScalar.val_xor, hi]) as ⟨r, hr⟩
    exact hr
  · have he : u.val = size.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [hv, he]
termination_by size.val - u.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem subspace_polynomial.spec (m : Std.Usize) (x : Std.U16) (exp log : Table)
    (h : TableSpec exp log) (hm : m.val < 16) :
    formal.environment.model.reference.subspace_polynomial m x exp log ⦃ r => r.val = x.val >>> m.val ⦄ := by
  unfold formal.environment.model.reference.subspace_polynomial
  have hnb := numBits_ge
  have hsz := usize_size_ge
  step as ⟨size, hsize⟩
  have hp : 2 ^ m.val < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hm
  have hsize' : size.val = 2 ^ m.val := by
    rw [hsize, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  step with subspace_polynomial_loop.spec x exp log size 1#u16 0#usize h (by simp) (by omega)
    (by simp [gprod]) as ⟨r, hr⟩
  rw [hr, hsize']
  exact W_eq_shift m.val (by omega) x.val (u16_lt x)

theorem subspace_polynomial_is_shift_true (input : formal.claims.inputs.SubspacePolynomialIsShift) :
    formal.claims.subspace_polynomial_is_shift input = RustM.ok true := by
  obtain ⟨m, x⟩ := input
  apply ok_true
  unfold formal.claims.subspace_polynomial_is_shift
  simp only []
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step*

end
end commonware_verification_reed_solomon.subspace
