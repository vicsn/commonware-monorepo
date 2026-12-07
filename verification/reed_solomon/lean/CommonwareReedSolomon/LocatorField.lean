module
public import CommonwareReedSolomon.Locator
public import CommonwareReedSolomon.GF
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # The erasure locator from its logarithm

For erased positions `E`, the locator is the product of `x + w j` over `j` in `E`. This file proves
that a number congruent modulo 65535 to the sum of the logarithms of `i ^^^ j` over the erased
`j` other than `i` is the logarithm of the product of `w i + w j` over those `j`: the locator at a
received point and its derivative at an erased one. Multiplying through that logarithm multiplies
by this product, and through `GF_MODULUS` minus it by the inverse. Checked; nothing here is
trusted. -/

namespace commonware_verification_reed_solomon.locator_field
open Finset Polynomial
open commonware_verification_reed_solomon.locator
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.gf
@[expose] public section
noncomputable section

/-! ## Points and powers -/

/-- The point `x`: the element with Cantor coordinates `x`, reduced below 65536. -/
def pt (x : Nat) : GF := ⟨x % 65536, Nat.mod_lt _ (by decide)⟩

theorem pt_val (x : Nat) (hx : x < 65536) : (pt x).val = x := Nat.mod_eq_of_lt hx

theorem pt_xor (a b : Nat) : pt (a ^^^ b) = pt a + pt b :=
  GF.ext (Nat.xor_mod_two_pow (n := 16))

theorem pt_add_ne_zero (a b : Nat) (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) :
    pt a + pt b ≠ 0 := by
  intro e
  have := congrArg GF.val e
  rw [GF.val_add, pt_val a ha, pt_val b hb, GF.val_zero, Nat.xor_eq_zero_iff] at this
  exact h this

/-- The element with logarithm `n`. -/
def gx (n : Nat) : GF := ⟨gexp n, gexp_lt n⟩

@[simp] theorem gx_val (n : Nat) : (gx n).val = gexp n := rfl

theorem gx_zero : gx 0 = 1 := GF.ext ofPoly_one

theorem gx_add (m n : Nat) : gx (m + n) = gx m * gx n := by
  apply GF.ext
  show gexp (m + n) = gmul (gexp m) (gexp n)
  unfold gmul gexp
  rw [toPoly_ofPoly _ (pw_lt m), toPoly_ofPoly _ (pw_lt n), pmul_pw_pw]

/-- Logarithms count modulo `GF_MODULUS`. -/
theorem gx_congr (m n : Nat) (h : m % 65535 = n % 65535) : gx m = gx n := by
  apply GF.ext
  show gexp m = gexp n
  unfold gexp
  rw [← pw_mod m, ← pw_mod n, h]

theorem gx_modulus : gx 65535 = 1 := by
  rw [gx_congr 65535 0 (by decide), gx_zero]

theorem gx_sum {ι : Type} (s : Finset ι) (f : ι → Nat) :
    gx (∑ j ∈ s, f j) = ∏ j ∈ s, gx (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gx_zero
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, gx_add, ih]

/-- `GF_MODULUS` minus a logarithm is the logarithm of the inverse. -/
theorem gx_inv (v : Nat) (hv : v ≤ 65535) : gx (65535 - v) = (gx v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← gx_add, Nat.sub_add_cancel hv, gx_modulus]

theorem gx_log (exp log : Table) (h : TableSpec exp log) (b : Nat) (hb0 : b ≠ 0)
    (hb : b < 65536) : gx (get log b) = pt b :=
  GF.ext (by rw [gx_val, gexp_log exp log h b hb0 hb, pt_val b hb])

/-- Production's `mul` by a logarithm, in the field. -/
theorem fmul_eq (a n : Nat) (ha : a < 65536) : fmul a n = (pt a * gx n).val := by
  rw [fmul_eq_gmul, GF.val_mul, pt_val a ha, gx_val]

/-! ## The logarithm of the locator -/

/-- The logarithm table as residues, with zero for the element zero. -/
def logZ (log : Table) (j : Nat) : Z := if j = 0 then 0 else (get log j : Z)

theorem logZ_zero (log : Table) : logZ log 0 = 0 := rfl

/-- The product of `w i + w j` over the erased positions `j` other than `i`. -/
def locProd (E : Finset Nat) (i : Nat) : GF := ∏ j ∈ E.erase i, (pt i + pt j)

/-- At a received position this is the product over all erased positions. -/
theorem locProd_of_not_mem (E : Finset Nat) (i : Nat) (h : i ∉ E) :
    locProd E i = ∏ j ∈ E, (pt i + pt j) := by
  unfold locProd
  rw [erase_eq_of_notMem h]

theorem locProd_ne_zero (E : Finset Nat) (hE : ∀ j ∈ E, j < 65536) (i : Nat) (hi : i < 65536) :
    locProd E i ≠ 0 := by
  unfold locProd
  rw [prod_ne_zero_iff]
  intro j hj
  rw [mem_erase] at hj
  exact pt_add_ne_zero i j hi (hE j hj.2) (fun e => hj.1 e.symm)

/-- A number congruent to the sum of the logarithms of `i ^^^ j` over the erased `j` other than
`i` is the logarithm of `locProd E i`. -/
theorem gx_locator (exp log : Table) (h : TableSpec exp log) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 65536) (i : Nat) (hi : i < 65536) (v : Nat)
    (hv : (v : Z) = ∑ j ∈ E.erase i, logZ log (i ^^^ j)) : gx v = locProd E i := by
  have hne : ∀ j ∈ E.erase i, i ^^^ j ≠ 0 := by
    intro j hj
    rw [mem_erase] at hj
    rw [Ne, Nat.xor_eq_zero_iff]
    exact fun e => hj.1 e.symm
  have h1 : ∑ j ∈ E.erase i, logZ log (i ^^^ j)
      = ((∑ j ∈ E.erase i, get log (i ^^^ j) : Nat) : Z) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    unfold logZ
    simp only [hne j hj, ↓reduceIte]
  rw [h1, cast_eq_iff] at hv
  rw [gx_congr _ _ hv, gx_sum]
  apply prod_congr rfl
  intro j hj
  have hj' := (mem_erase.1 hj).2
  rw [gx_log exp log h _ (hne j hj) (Nat.xor_lt_two_pow (n := 16) hi (hE j hj')), pt_xor]

/-- Multiplying through the computed logarithm multiplies by `locProd E i`. -/
theorem fmul_locator (exp log : Table) (h : TableSpec exp log) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 65536) (i : Nat) (hi : i < 65536) (v : Nat)
    (hv : (v : Z) = ∑ j ∈ E.erase i, logZ log (i ^^^ j)) (a : Nat) (ha : a < 65536) :
    fmul a v = (pt a * locProd E i).val := by
  rw [fmul_eq a v ha, gx_locator exp log h E hE i hi v hv]

/-- Multiplying through `GF_MODULUS` minus the computed logarithm divides by `locProd E i`. -/
theorem fmul_locator_inv (exp log : Table) (h : TableSpec exp log) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 65536) (i : Nat) (hi : i < 65536) (v : Nat) (hv' : v ≤ 65535)
    (hv : (v : Z) = ∑ j ∈ E.erase i, logZ log (i ^^^ j)) (a : Nat) (ha : a < 65536) :
    fmul a (65535 - v) = (pt a * (locProd E i)⁻¹).val := by
  rw [fmul_eq a _ ha, gx_inv v hv', gx_locator exp log h E hE i hi v hv]

/-! ## The locator polynomial -/

/-- The erasure locator: the product of `X + w j` over the erased positions. -/
def locPoly (E : Finset Nat) : GF[X] := ∏ j ∈ E, (X + C (pt j))

/-- At a received position `locProd` is the value of the locator. -/
theorem eval_locPoly (E : Finset Nat) (i : Nat) (h : i ∉ E) :
    eval (pt i) (locPoly E) = locProd E i := by
  unfold locPoly
  rw [locProd_of_not_mem E i h, eval_prod]
  simp

/-- At an erased position `locProd` is the value of the derivative of the locator. -/
theorem eval_derivative_locPoly (E : Finset Nat) (i : Nat) (h : i ∈ E) :
    eval (pt i) (derivative (locPoly E)) = locProd E i := by
  unfold locPoly locProd
  rw [derivative_prod_finset, eval_finsetSum, sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    have hz : pt i + pt i = 0 := GF.ext (Nat.xor_self _)
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨hji.symm, h⟩) (by simp [hz]), zero_mul]
  · exact fun hn => absurd h hn

end
end
end commonware_verification_reed_solomon.locator_field
