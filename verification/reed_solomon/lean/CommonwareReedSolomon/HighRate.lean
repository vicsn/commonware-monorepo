module
public import CommonwareReedSolomon.Novel

/-! # Chunks of a transform and the high-rate encoder

A transform of `2^mu * 2^kappa` points is `2^kappa` chunks of `2^mu` points. On chunk `q'` the
polynomial with coefficients `c` agrees with the polynomial of `2^mu` coefficients
`chunkCoeff c mu kappa q'`. The sum over all chunks of these coefficients is the top chunk of
`c`, so the polynomial has degree below `2^mu * 2^kappa - 2^mu` exactly when the sum vanishes:
this is why the high-rate encoder XORs the inverse transforms of the data chunks. No claim
depends on this file: it is for later layers. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.high_rate
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.gf commonware_verification_reed_solomon.novel
open Polynomial Finset
@[expose] public section
noncomputable section

/-- A sum over `Q * M` indices is a sum over `Q` chunks of `M` indices. -/
theorem sum_range_chunks (f : Nat → GF) (Q M : Nat) :
    ∑ j ∈ range (Q * M), f j = ∑ q ∈ range Q, ∑ s ∈ range M, f (q * M + s) := by
  induction Q with
  | zero => rw [Nat.zero_mul, range_zero, sum_empty, sum_empty]
  | succ Q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The value of a basis polynomial as a product over the bits below `n`. -/
theorem xb_eq_prod_range (j x n : Nat) (hn : n ≤ 16) (hj : j < 2 ^ n) :
    xb j x = ∏ i ∈ range n, if j.testBit i then w (x >>> i) else 1 := by
  unfold xb bitsOf
  rw [prod_filter, show 16 = n + (16 - n) by omega, prod_range_add]
  rw [prod_eq_one (s := range (16 - n)), mul_one]
  intro i _
  have : j.testBit (n + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [this, Bool.false_eq_true, ↓reduceIte]

theorem prod_range_split (g : Nat → GF) (n : Nat) (hn : n ≤ 16) :
    ∏ i ∈ range 16, g i = (∏ i ∈ range n, g i) * ∏ i ∈ range (16 - n), g (n + i) := by
  rw [← prod_range_add]
  congr 2
  omega

/-- The basis splits along chunks: the high bits of the index see only the chunk. -/
theorem xb_chunk (mu q s q' t : Nat) (hmu : mu ≤ 16) (hq : q < 2 ^ (16 - mu))
    (hs : s < 2 ^ mu) (ht : t < 2 ^ mu) :
    xb (q * 2 ^ mu + s) (q' * 2 ^ mu + t) = xb q q' * xb s (q' * 2 ^ mu + t) := by
  have hpos : 0 < 2 ^ mu := Nat.two_pow_pos mu
  have hj : q * 2 ^ mu + s < 2 ^ 16 := by
    have h1 : 2 ^ 16 = 2 ^ (16 - mu) * 2 ^ mu := by rw [← pow_add]; congr 1; omega
    have h2 : (q + 1) * 2 ^ mu ≤ 2 ^ (16 - mu) * 2 ^ mu := Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at h2
    omega
  rw [xb_eq_prod_range _ _ 16 (by omega) hj, xb_eq_prod_range q q' (16 - mu) (by omega) hq,
    xb_eq_prod_range s _ mu hmu hs, prod_range_split _ mu hmu, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i _
    have e1 : (q * 2 ^ mu + s).testBit (mu + i) = q.testBit i := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hs]
      simp
    have e2 : (q' * 2 ^ mu + t) >>> (mu + i) = q' >>> i := by
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ mu, Nat.mul_comm,
        Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
    rw [e1, e2]
  · apply prod_congr rfl
    intro i hi
    have e1 : (q * 2 ^ mu + s).testBit i = s.testBit i := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hs]
      simp [mem_range.mp hi]
    rw [e1]

/-- Coefficient `s` of the polynomial of `2^mu` coefficients that agrees with `c` on chunk
`q'`. -/
def chunkCoeff (c : Nat → GF) (mu kappa q' s : Nat) : GF :=
  ∑ q ∈ range (2 ^ kappa), c (q * 2 ^ mu + s) * xb q q'

/-- On chunk `q'` the transform of `2^mu * 2^kappa` coefficients is a transform of `2^mu`. -/
theorem novEval_chunk (c : Nat → GF) (mu kappa q' t : Nat) (h : mu + kappa ≤ 16)
    (ht : t < 2 ^ mu) :
    novEval c (2 ^ kappa * 2 ^ mu) (q' * 2 ^ mu + t) =
      novEval (chunkCoeff c mu kappa q') (2 ^ mu) (q' * 2 ^ mu + t) := by
  unfold novEval chunkCoeff
  rw [sum_range_chunks]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro q hq
  have hq' : q < 2 ^ (16 - mu) :=
    Nat.lt_of_lt_of_le (mem_range.mp hq) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [xb_chunk mu q s q' t (by omega) hq' (mem_range.mp hs) ht, mul_assoc]

/-- The same, for the polynomials. -/
theorem nov_chunk_eval (c : Nat → GF) (mu kappa q' t : Nat) (h : mu + kappa ≤ 16)
    (ht : t < 2 ^ mu) (hx : q' * 2 ^ mu + t < 65536) :
    eval (w (q' * 2 ^ mu + t)) (nov c (2 ^ kappa * 2 ^ mu)) =
      eval (w (q' * 2 ^ mu + t)) (nov (chunkCoeff c mu kappa q') (2 ^ mu)) := by
  rw [nov_eval _ _ _ hx, nov_eval _ _ _ hx, novEval_chunk c mu kappa q' t h ht]

theorem xb_one (x : Nat) : xb 1 x = w x := by
  have := xb_add_two_pow 0 0 x (by decide) (Nat.zero_testBit 0)
  rw [xb_zero, one_mul, Nat.shiftRight_zero] at this
  exact this

/-- The sum of a basis polynomial over the first `2^k` points: one for the last polynomial of
the block and zero for the others. -/
theorem sum_xb (k q : Nat) (hk : k ≤ 16) (hq : q < 2 ^ k) :
    ∑ x ∈ range (2 ^ k), xb q x = if q = 2 ^ k - 1 then 1 else 0 := by
  induction k generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst this
    rw [pow_zero, sum_range_one, xb_zero]
    rfl
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hq1 : q / 2 < 2 ^ k := by rw [pow_succ] at hq; omega
    have hq2 : q / 2 < 2 ^ (16 - 1) :=
      Nat.lt_of_lt_of_le hq1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hsplit : ∀ y b, b < 2 → xb q (y * 2 + b) = xb (q / 2) y * xb (q % 2) (y * 2 + b) := by
      intro y b hb
      have := xb_chunk 1 (q / 2) (q % 2) y b (by decide) hq2 (by omega) (by omega)
      rw [pow_one, show q / 2 * 2 + q % 2 = q by omega] at this
      exact this
    have hpair : ∀ y, xb q (y * 2 + 0) + xb q (y * 2 + 1) =
        if q % 2 = 1 then xb (q / 2) y else 0 := by
      intro y
      rw [hsplit y 0 (by decide), hsplit y 1 (by decide), ← mul_add]
      rcases Nat.mod_two_eq_zero_or_one q with h | h
      · rw [h, xb_zero, xb_zero, add_self, mul_zero]
        rfl
      · rw [h, xb_one, xb_one, w_succ_even _ (by omega), Nat.add_zero, ← add_assoc, add_self,
          zero_add, mul_one]
        rfl
    rw [pow_succ, sum_range_chunks]
    simp only [sum_range_succ, sum_range_zero, zero_add, hpair]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have hne : ¬ q = 2 ^ k * 2 - 1 := by omega
      simp only [h, zero_ne_one, hne, ↓reduceIte, sum_const_zero]
    · simp only [h, ↓reduceIte]
      rw [ih (q / 2) (by omega) hq1]
      by_cases e : q / 2 = 2 ^ k - 1
      · have he : q = 2 ^ k * 2 - 1 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true e), ite_eq_left_of_eq_true _ _ (eq_true he)]
      · have hne : ¬ q = 2 ^ k * 2 - 1 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false e), ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- The sum over the chunks of the chunk coefficients is the top chunk of the coefficients. -/
theorem sum_chunkCoeff (c : Nat → GF) (mu kappa s : Nat) (hk : kappa ≤ 16) :
    ∑ q' ∈ range (2 ^ kappa), chunkCoeff c mu kappa q' s =
      c ((2 ^ kappa - 1) * 2 ^ mu + s) := by
  have hpos : 0 < 2 ^ kappa := Nat.two_pow_pos kappa
  unfold chunkCoeff
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single (2 ^ kappa - 1)]
  · rw [sum_xb kappa _ hk (by omega)]
    simp only [↓reduceIte, mul_one]
  · intro q hq hne
    rw [sum_xb kappa q hk (mem_range.mp hq)]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

/-- The polynomial leaves the top chunk of coefficients empty exactly when the chunk
coefficients sum to zero. -/
theorem nov_degree_lt_iff_sum_chunkCoeff (c : Nat → GF) (mu kappa : Nat) (h : mu + kappa ≤ 16) :
    (nov c (2 ^ kappa * 2 ^ mu)).degree < (2 ^ kappa * 2 ^ mu - 2 ^ mu : Nat) ↔
      ∀ s < 2 ^ mu, ∑ q' ∈ range (2 ^ kappa), chunkCoeff c mu kappa q' s = 0 := by
  have hN : 2 ^ kappa * 2 ^ mu ≤ 65536 := by
    have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← pow_add]
    exact this
  have hpos : 0 < 2 ^ kappa := Nat.two_pow_pos kappa
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ kappa = Q + 1 := ⟨2 ^ kappa - 1, by omega⟩
  have e1 : 2 ^ kappa * 2 ^ mu = Q * 2 ^ mu + 2 ^ mu := by rw [hQ, Nat.succ_mul]
  have e2 : 2 ^ kappa - 1 = Q := by omega
  rw [nov_degree_lt_iff c _ _ hN (Nat.sub_le _ _)]
  simp only [sum_chunkCoeff c mu kappa _ (by omega : kappa ≤ 16), e2]
  rw [e1]
  constructor
  · intro hc s hs
    exact hc _ (by omega) (by omega)
  · intro hc j h1 h2
    have := hc (j - Q * 2 ^ mu) (by omega)
    rwa [show Q * 2 ^ mu + (j - Q * 2 ^ mu) = j by omega] at this

end
end
end commonware_verification_reed_solomon.high_rate
