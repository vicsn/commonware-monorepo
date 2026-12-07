module
public import CommonwareReedSolomon.Novel

/-! # The erasure locator polynomial

`loc E` is the monic polynomial that vanishes exactly at the points of `E`. For a polynomial
`f`, the derivative of `f * loc E` at an erased point is `f` times the derivative of the
locator there, which is not zero: this is how the decoder restores `f` at the erased points. No
claim depends on this file: it is for later layers. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.erasure_locator
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.gf commonware_verification_reed_solomon.novel
open Polynomial Finset
@[expose] public section
noncomputable section

/-- The erasure locator of the set `E` of points. -/
def loc (E : Finset Nat) : GF[X] := ∏ j ∈ E, (X - C (w j))

theorem loc_monic (E : Finset Nat) : (loc E).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem loc_natDegree (E : Finset Nat) : (loc E).natDegree = E.card := by
  unfold loc
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem loc_degree (E : Finset Nat) : (loc E).degree = E.card := by
  rw [degree_eq_natDegree (loc_monic E).ne_zero, loc_natDegree]

/-- The value of the locator at a point. -/
theorem loc_eval (E : Finset Nat) (i : Nat) :
    eval (w i) (loc E) = ∏ j ∈ E, (w i + w j) := by
  unfold loc
  rw [eval_prod]
  apply prod_congr rfl
  intro j _
  rw [eval_sub, eval_X, eval_C, sub_eq_add]

theorem loc_eval_of_mem (E : Finset Nat) (i : Nat) (hi : i ∈ E) : eval (w i) (loc E) = 0 := by
  rw [loc_eval]
  exact prod_eq_zero hi (add_self _)

/-- The locator vanishes exactly at the points of `E`. -/
theorem loc_eval_eq_zero_iff (E : Finset Nat) (i : Nat) (hE : ∀ j ∈ E, j < 65536)
    (hi : i < 65536) : eval (w i) (loc E) = 0 ↔ i ∈ E := by
  constructor
  · intro h
    rw [loc_eval, prod_eq_zero_iff] at h
    obtain ⟨j, hj, e⟩ := h
    rw [(w_add_eq_zero i j hi (hE j hj)).mp e]
    exact hj
  · exact loc_eval_of_mem E i

/-- The derivative of the locator at one of its points. -/
theorem loc_derivative_eval (E : Finset Nat) (i : Nat) (hi : i ∈ E) :
    eval (w i) (derivative (loc E)) = ∏ j ∈ E.erase i, (w i + w j) := by
  unfold loc
  rw [derivative_prod_finset, eval_finsetSum, sum_eq_single i]
  · rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
    apply prod_congr rfl
    intro j _
    rw [eval_sub, eval_X, eval_C, sub_eq_add]
  · intro a _ hne
    rw [eval_mul, eval_prod,
      prod_eq_zero (mem_erase.mpr ⟨fun e => hne e.symm, hi⟩)
        (by rw [eval_sub, eval_X, eval_C, sub_self]), zero_mul]
  · intro h
    exact absurd hi h

/-- The derivative of the locator does not vanish at its points. -/
theorem loc_derivative_eval_ne_zero (E : Finset Nat) (i : Nat) (hE : ∀ j ∈ E, j < 65536)
    (hi : i ∈ E) : eval (w i) (derivative (loc E)) ≠ 0 := by
  rw [loc_derivative_eval E i hi, prod_ne_zero_iff]
  intro j hj e
  have h := mem_erase.mp hj
  exact h.1 ((w_add_eq_zero i j (hE i hi) (hE j h.2)).mp e).symm

/-! ## The decoding identity -/

/-- At an erased point, the derivative of `f * loc E` is `f` times the derivative of the
locator. -/
theorem derivative_mul_loc_eval (f : GF[X]) (E : Finset Nat) (i : Nat) (hi : i ∈ E) :
    eval (w i) (derivative (f * loc E)) = eval (w i) f * eval (w i) (derivative (loc E)) := by
  rw [derivative_mul, eval_add, eval_mul, eval_mul, loc_eval_of_mem E i hi, mul_zero, zero_add]

/-- The decoder's last step: dividing by the derivative of the locator restores `f`. -/
theorem decode_erased (f : GF[X]) (E : Finset Nat) (i : Nat) (hE : ∀ j ∈ E, j < 65536)
    (hi : i ∈ E) :
    eval (w i) f =
      eval (w i) (derivative (f * loc E)) * (eval (w i) (derivative (loc E)))⁻¹ := by
  rw [derivative_mul_loc_eval f E i hi, mul_assoc,
    mul_inv_cancel₀ (loc_derivative_eval_ne_zero E i hE hi), mul_one]

/-- At every point, the product with the locator has the product of the values. -/
theorem mul_loc_eval (f : GF[X]) (E : Finset Nat) (i : Nat) :
    eval (w i) (f * loc E) = eval (w i) f * ∏ j ∈ E, (w i + w j) := by
  rw [eval_mul, loc_eval]

/-- The product with the locator fits the transform when enough points are received. -/
theorem mul_loc_degree_lt (f : GF[X]) (E : Finset Nat) (N : Nat)
    (hf : f.degree < (N - E.card : Nat)) : (f * loc E).degree < N := by
  by_cases h0 : f = 0
  · rw [h0, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _
  · have h1 := (natDegree_lt_iff_degree_lt h0).mpr hf
    have h2 : f * loc E ≠ 0 := mul_ne_zero h0 (loc_monic E).ne_zero
    rw [← natDegree_lt_iff_degree_lt h2, natDegree_mul h0 (loc_monic E).ne_zero, loc_natDegree]
    omega

/-! ## Interpolation -/

/-- Any values at the points of `S` are the values of a polynomial of degree below the size
of `S`. -/
theorem interpolate_exists (S : Finset Nat) (hS : ∀ x ∈ S, x < 65536) (v : Nat → GF) :
    ∃ p : GF[X], p.degree < S.card ∧ ∀ x ∈ S, eval (w x) p = v x := by
  refine ⟨∑ x ∈ S, C (v x * (eval (w x) (derivative (loc S)))⁻¹) * loc (S.erase x),
    ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_sum_le _ _)
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro x hx
    apply lt_of_le_of_lt (degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add degree_C_le le_rfl)
    rw [zero_add, loc_degree, card_erase_of_mem hx]
    have := card_pos.mpr ⟨x, hx⟩
    exact_mod_cast Nat.sub_lt this Nat.one_pos
  · intro x hx
    rw [eval_finsetSum, sum_eq_single x]
    · rw [eval_mul, eval_C, loc_eval, ← loc_derivative_eval S x hx, mul_assoc,
        inv_mul_cancel₀ (loc_derivative_eval_ne_zero S x hS hx), mul_one]
    · intro a _ hne
      rw [eval_mul, loc_eval_of_mem _ x (mem_erase.mpr ⟨fun e => hne e.symm, hx⟩), mul_zero]
    · intro h
      exact absurd hx h

/-- Any values at `n` points are the values of a polynomial with `n` coefficients in the
novel basis. With `novEval_inj` the coefficients are unique. -/
theorem novEval_surj (S : Finset Nat) (hS : ∀ x ∈ S, x < 65536) (v : Nat → GF) :
    ∃ c : Nat → GF, ∀ x ∈ S, novEval c S.card x = v x := by
  have hcard : S.card ≤ 65536 := by
    have := card_le_card (fun x hx => mem_range.mpr (hS x hx) : S ⊆ range 65536)
    rwa [card_range] at this
  obtain ⟨p, hp, hv⟩ := interpolate_exists S hS v
  obtain ⟨c, hc⟩ := nov_exists p S.card hcard hp
  refine ⟨c, fun x hx => ?_⟩
  rw [← nov_eval c _ x (hS x hx), ← hc, hv x hx]

end
end
end commonware_verification_reed_solomon.erasure_locator
