module
public import CommonwareReedSolomon.Novel

/-! # The formal derivative in the novel basis

The derivative of `X_j` is the sum of `X_(j - 2^i)` over the set bits `i` of `j`, because every
subspace polynomial has derivative one. So the derivative acts on coefficients as `derivCoeff`:
output `k` is the sum of the inputs `k + 2^b` over the clear bits `b` of `k`. No claim depends on
this file: it is for later layers. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.gf commonware_verification_reed_solomon.novel
open Polynomial Finset
@[expose] public section
noncomputable section

/-- The derivative of a basis polynomial. -/
theorem Xb_derivative (j : Nat) : derivative (Xb j) = ∑ i ∈ bitsOf j, Xb (j - 2 ^ i) := by
  rw [Xb, derivative_prod_finset]
  apply sum_congr rfl
  intro i hi
  have h := (mem_bitsOf i j).mp hi
  rw [Wp_derivative i (by omega), mul_one, (sub_two_pow j i h.2).2, Xb, bitsOf_xor_set j i h.2]

/-- Coefficient `k` of the derivative of the polynomial with coefficients `c 0 .. c (n - 1)`:
the sum of `c (k + 2^b)` over the clear bits `b` of `k` with `k + 2^b < n`. -/
def derivCoeff (c : Nat → GF) (n k : Nat) : GF :=
  ∑ b ∈ (range 16).filter (fun b => k.testBit b = false ∧ k + 2 ^ b < n), c (k + 2 ^ b)

theorem derivative_layer (c : Nat → GF) (n i : Nat) :
    ∑ j ∈ (range n).filter (fun j => j.testBit i = true), C (c j) * Xb (j - 2 ^ i) =
      ∑ k ∈ (range n).filter (fun k => k.testBit i = false ∧ k + 2 ^ i < n),
        C (c (k + 2 ^ i)) * Xb k := by
  apply sum_nbij' (fun j => j - 2 ^ i) (fun k => k + 2 ^ i)
  · intro j hj
    have h := mem_filter.mp hj
    have h1 := mem_range.mp h.1
    have h2 := sub_two_pow j i h.2
    have h3 := Nat.two_pow_pos i
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_, by omega⟩
    rw [h2.2, Nat.testBit_xor, h.2, Nat.testBit_two_pow_self]
    rfl
  · intro k hk
    have h := mem_filter.mp hk
    rw [mem_filter, mem_range]
    refine ⟨h.2.2, ?_⟩
    rw [add_two_pow k i h.2.1, Nat.testBit_xor, h.2.1, Nat.testBit_two_pow_self]
    rfl
  · intro j hj
    have h2 := sub_two_pow j i (mem_filter.mp hj).2
    omega
  · intro k _
    omega
  · intro j hj
    have h2 := sub_two_pow j i (mem_filter.mp hj).2
    rw [show j - 2 ^ i + 2 ^ i = j by omega]

/-- The derivative acts on coefficients as `derivCoeff`. -/
theorem nov_derivative (c : Nat → GF) (n : Nat) :
    derivative (nov c n) = nov (derivCoeff c n) n := by
  have hl : derivative (nov c n) =
      ∑ i ∈ range 16, ∑ j ∈ (range n).filter (fun j => j.testBit i = true),
        C (c j) * Xb (j - 2 ^ i) := by
    unfold nov
    rw [derivative_sum]
    simp only [derivative_C_mul, Xb_derivative, mul_sum, bitsOf, sum_filter, mul_ite, mul_zero]
    rw [sum_comm]
  have hr : nov (derivCoeff c n) n =
      ∑ i ∈ range 16,
        ∑ k ∈ (range n).filter (fun k => k.testBit i = false ∧ k + 2 ^ i < n),
          C (c (k + 2 ^ i)) * Xb k := by
    unfold nov derivCoeff
    simp only [map_sum, sum_mul, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  rw [hl, hr]
  apply sum_congr rfl
  intro i _
  exact derivative_layer c n i

/-- The values of the derivative, without polynomials. -/
theorem nov_derivative_eval (c : Nat → GF) (n x : Nat) (hx : x < 65536) :
    eval (w x) (derivative (nov c n)) = novEval (derivCoeff c n) n x := by
  rw [nov_derivative, nov_eval _ _ _ hx]

end
end
end commonware_verification_reed_solomon.novel_derivative
