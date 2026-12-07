module
public import CommonwareReedSolomon.GF
public import CommonwareReedSolomon.Subspace
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # The novel polynomial basis

Polynomials over GF(2^16) in the basis of the additive FFT. The point `w x` is the element with
Cantor coordinates `x`. `Wp m` is the subspace polynomial of the span of the first `m` basis
elements, `Xb j` is the product of `Wp i` over the set bits `i` of `j`, and `nov c n` is the
polynomial with coefficients `c 0 .. c (n - 1)` in the basis `Xb`. `novEval` is its value at a
point, stated without polynomials, with the butterfly identities of the transform. No claim
depends on this file: it is for later layers. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.novel
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.subspace commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.scalar
open Polynomial Finset
@[expose] public section
noncomputable section

/-! ## Points -/

/-- The point `x`: the element with Cantor coordinates `x`, reduced below 65536. -/
def w (x : Nat) : GF := ⟨x % 65536, Nat.mod_lt _ (by decide)⟩

theorem w_val (x : Nat) (hx : x < 65536) : (w x).val = x := Nat.mod_eq_of_lt hx

@[simp] theorem w_zero : w 0 = 0 := rfl

@[simp] theorem w_one : w 1 = 1 := rfl

theorem w_val_self (a : GF) : w a.val = a := GF.ext (Nat.mod_eq_of_lt a.lt)

/-- XOR of coordinates is addition of points. -/
theorem w_xor (a b : Nat) : w (a ^^^ b) = w a + w b :=
  GF.ext (Nat.xor_mod_two_pow (n := 16))

theorem w_inj (a b : Nat) (ha : a < 65536) (hb : b < 65536) (h : w a = w b) : a = b := by
  have := congrArg GF.val h
  rwa [w_val a ha, w_val b hb] at this

theorem add_self (a : GF) : a + a = 0 := GF.ext (Nat.xor_self _)

theorem sub_eq_add (a b : GF) : a - b = a + b := by
  rw [sub_eq_add_neg]
  rfl

theorem add_eq_zero (a b : GF) : a + b = 0 ↔ a = b := by
  rw [← sub_eq_add, sub_eq_zero]

/-- Distinct points differ. -/
theorem w_add_eq_zero (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    w a + w b = 0 ↔ a = b := by
  rw [add_eq_zero]
  exact ⟨w_inj a b ha hb, fun h => by rw [h]⟩

/-- The successor of an even number is the point plus one. -/
theorem w_succ_even (a : Nat) (h : a % 2 = 0) : w (a + 1) = w a + 1 := by
  rw [← w_one, ← w_xor]
  congr 1
  have := xor_disjoint 1 (a / 2) 1 (by decide)
  rw [show 2 ^ 1 * (a / 2) = a by omega, Nat.xor_comm] at this
  exact this.symm

/-- Polynomials over the field have characteristic two. -/
theorem poly_add_self (p : GF[X]) : p + p = 0 := by
  have h : (1 + 1 : GF) = 0 := add_self 1
  calc p + p = C (1 + 1 : GF) * p := by rw [C_add, C_1, add_mul, one_mul]
    _ = 0 := by rw [h, C_0, zero_mul]

theorem val_prod_range (f : Nat → GF) (n : Nat) :
    (∏ u ∈ range n, f u).val = gprod (fun u => (f u).val) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, GF.val_mul, ih, gprod]

/-! ## Polynomials are determined by their values -/

/-- A polynomial with more roots among the points than its degree is zero. -/
theorem eq_zero_of_eval_points (p : GF[X]) (S : Finset Nat) (hS : ∀ x ∈ S, x < 65536)
    (hdeg : p.natDegree < S.card) (h : ∀ x ∈ S, eval (w x) p = 0) : p = 0 := by
  classical
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image w)
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact h x hx
  · rw [card_image_of_injOn]
    · exact hdeg
    · intro a ha b hb hab
      exact w_inj a b (hS a ha) (hS b hb) hab

/-- Two polynomials of degree below `n` that agree at `n` points are equal. -/
theorem eq_of_eval_points (p q : GF[X]) (n : Nat) (hp : p.degree < n) (hq : q.degree < n)
    (S : Finset Nat) (hS : ∀ x ∈ S, x < 65536) (hcard : n ≤ S.card)
    (h : ∀ x ∈ S, eval (w x) p = eval (w x) q) : p = q := by
  rw [← sub_eq_zero]
  by_contra hne
  apply hne
  apply eq_zero_of_eval_points (p - q) S hS
  · have hd : (p - q).degree < n := lt_of_le_of_lt (degree_sub_le p q) (max_lt hp hq)
    exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt hne).mpr hd) hcard
  · intro x hx
    rw [eval_sub, h x hx, sub_self]

/-! ## Subspace polynomials -/

/-- The subspace polynomial `W_m`: it vanishes on the points `0 .. 2^m`. -/
def Wp (m : Nat) : GF[X] := ∏ u ∈ range (2 ^ m), (X - C (w u))

theorem Wp_monic (m : Nat) : (Wp m).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem Wp_natDegree (m : Nat) : (Wp m).natDegree = 2 ^ m := by
  unfold Wp
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

/-- At a point, `W_m` is a shift of Cantor coordinates. -/
theorem Wp_eval (m x : Nat) (hm : m ≤ 16) (hx : x < 65536) :
    eval (w x) (Wp m) = w (x >>> m) := by
  have hlt : x >>> m < 65536 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
  apply GF.ext
  unfold Wp
  rw [eval_prod, val_prod_range, w_val _ hlt, ← W_eq_shift m hm x hx]
  apply gprod_congr
  intro u hu
  have hu' : u < 65536 :=
    Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hm)
  rw [eval_sub, eval_X, eval_C, sub_eq_add, GF.val_add, w_val x hx, w_val u hu']

theorem Wp_zero : Wp 0 = X := by
  unfold Wp
  rw [pow_zero, prod_range_one, w_zero, C_0, sub_zero]

/-- `W_(m+1) = W_m^2 + W_m`. -/
theorem Wp_succ (m : Nat) (hm : m + 1 ≤ 16) : Wp (m + 1) = Wp m ^ 2 + Wp m := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hsq : (Wp m ^ 2).natDegree = 2 ^ (m + 1) := by
    rw [(Wp_monic m).natDegree_pow, Wp_natDegree]
    omega
  have hlt : (Wp m).degree < (Wp m ^ 2).degree := by
    apply degree_lt_degree
    rw [hsq, Wp_natDegree]
    omega
  have hmon : (Wp m ^ 2 + Wp m).Monic := ((Wp_monic m).pow 2).add_of_left hlt
  have hdeg : (Wp m ^ 2 + Wp m).natDegree = 2 ^ (m + 1) := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, hsq]
  rw [← sub_eq_zero]
  by_contra hne
  apply hne
  apply eq_zero_of_eval_points _ (range 65536) (fun x hx => mem_range.mp hx)
  · have hd : (Wp (m + 1) - (Wp m ^ 2 + Wp m)).degree < (Wp (m + 1)).degree := by
      apply degree_sub_lt_left _ (Wp_monic _).ne_zero
      · rw [(Wp_monic _).leadingCoeff, hmon.leadingCoeff]
      · rw [degree_eq_natDegree (Wp_monic _).ne_zero, degree_eq_natDegree hmon.ne_zero,
          Wp_natDegree, hdeg]
    have := natDegree_lt_natDegree hne hd
    rw [Wp_natDegree] at this
    rw [card_range]
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hm)
  · intro x hx
    have hx' : x < 65536 := mem_range.mp hx
    have hlt : x >>> m < 65536 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx'
    rw [eval_sub, eval_add, eval_pow, Wp_eval _ _ hm hx', Wp_eval _ _ (by omega) hx', sub_eq_zero]
    apply GF.ext
    rw [pow_two, GF.val_add, GF.val_mul, w_val _ hlt, gmul_self_xor_self _ hlt,
      ← Nat.shiftRight_add]
    exact w_val _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx')

/-- The formal derivative of every subspace polynomial is one. -/
theorem Wp_derivative (m : Nat) (hm : m ≤ 16) : derivative (Wp m) = 1 := by
  induction m with
  | zero => rw [Wp_zero, derivative_X]
  | succ m ih =>
    rw [Wp_succ m hm, derivative_add, pow_two, derivative_mul, ih (by omega), one_mul, mul_one,
      poly_add_self, zero_add]

/-! ## Bits -/

/-- A clear bit is set by adding it or by XOR. -/
theorem add_two_pow (j i : Nat) (h : j.testBit i = false) : j + 2 ^ i = j ^^^ 2 ^ i := by
  have h0 : j / 2 ^ i % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have := of_decide_eq_false h
    omega
  have h1 := Nat.mod_pow_succ (x := j) (b := 2) (k := i)
  rw [h0, Nat.mul_zero, Nat.add_zero] at h1
  have h2 : j % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have h3 := Nat.div_add_mod j (2 ^ (i + 1))
  have h4 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, Nat.mul_comm]
  have e1 := xor_disjoint (j % 2 ^ (i + 1)) (j / 2 ^ (i + 1)) (i + 1)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
  have e2 := xor_disjoint (j % 2 ^ (i + 1)) 1 i (by omega)
  have e3 := xor_disjoint (2 ^ i * 1 + j % 2 ^ (i + 1)) (j / 2 ^ (i + 1)) (i + 1) (by omega)
  have e4 : j ^^^ 2 ^ i = 2 ^ (i + 1) * (j / 2 ^ (i + 1)) + (2 ^ i * 1 + j % 2 ^ (i + 1)) := by
    rw [← e3, ← e2, Nat.mul_one, Nat.xor_assoc, Nat.xor_comm (2 ^ i), ← Nat.xor_assoc, e1, h3]
  rw [e4]
  omega

/-- A set bit is cleared by subtracting it or by XOR. -/
theorem sub_two_pow (j i : Nat) (h : j.testBit i = true) :
    2 ^ i ≤ j ∧ j - 2 ^ i = j ^^^ 2 ^ i := by
  have hc : (j ^^^ 2 ^ i).testBit i = false := by
    rw [Nat.testBit_xor, h, Nat.testBit_two_pow_self]
    rfl
  have := add_two_pow _ i hc
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  omega

/-- The set bits of `j` below 16. -/
def bitsOf (j : Nat) : Finset Nat := (range 16).filter (fun i => j.testBit i)

theorem mem_bitsOf (i j : Nat) : i ∈ bitsOf j ↔ i < 16 ∧ j.testBit i = true := by
  unfold bitsOf
  rw [mem_filter, mem_range]

theorem bitsOf_zero : bitsOf 0 = ∅ := by
  ext i
  simp [mem_bitsOf]

theorem bitsOf_xor_clear (j m : Nat) (hm : m < 16) (h : j.testBit m = false) :
    bitsOf (j ^^^ 2 ^ m) = insert m (bitsOf j) := by
  ext k
  rw [mem_insert, mem_bitsOf, mem_bitsOf, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hk : m = k
  · subst hk
    simp [h, hm]
  · have hk' : ¬ k = m := fun e => hk e.symm
    simp [hk, hk']

theorem bitsOf_xor_set (j m : Nat) (h : j.testBit m = true) :
    bitsOf (j ^^^ 2 ^ m) = (bitsOf j).erase m := by
  ext k
  rw [mem_erase, mem_bitsOf, mem_bitsOf, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hk : m = k
  · subst hk
    simp [h]
  · have hk' : ¬ k = m := fun e => hk e.symm
    simp [hk, hk']

theorem sum_bits (j n : Nat) :
    ∑ i ∈ (range n).filter (fun i => j.testBit i), 2 ^ i = j % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hn : n ∉ (range n).filter (fun i => j.testBit i) := by simp
    have h1 := Nat.mod_pow_succ (x := j) (b := 2) (k := n)
    have h2 := Nat.testBit_eq_decide_div_mod_eq (x := j) (i := n)
    rw [range_add_one, filter_insert]
    by_cases h : j.testBit n = true
    · simp only [h, ↓reduceIte]
      rw [sum_insert hn, ih]
      rw [h] at h2
      have := of_decide_eq_true h2.symm
      rw [this] at h1
      omega
    · rw [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      rw [h] at h2
      have := of_decide_eq_false h2.symm
      have h3 : j / 2 ^ n % 2 = 0 := by omega
      rw [h3] at h1
      omega

theorem sum_bitsOf (j : Nat) (hj : j < 65536) : ∑ i ∈ bitsOf j, 2 ^ i = j := by
  unfold bitsOf
  rw [sum_bits]
  exact Nat.mod_eq_of_lt hj

/-! ## The basis -/

/-- The basis polynomial `X_j`: the product of `W_i` over the set bits `i` of `j`. -/
def Xb (j : Nat) : GF[X] := ∏ i ∈ bitsOf j, Wp i

/-- The value of `X_j` at the point `x`. -/
def xb (j x : Nat) : GF := ∏ i ∈ bitsOf j, w (x >>> i)

theorem Xb_monic (j : Nat) : (Xb j).Monic :=
  monic_prod_of_monic _ _ (fun i _ => Wp_monic i)

theorem Xb_natDegree (j : Nat) (hj : j < 65536) : (Xb j).natDegree = j := by
  unfold Xb
  rw [natDegree_prod_of_monic _ _ (fun i _ => Wp_monic i)]
  simp only [Wp_natDegree]
  exact sum_bitsOf j hj

theorem Xb_degree (j : Nat) (hj : j < 65536) : (Xb j).degree = j := by
  rw [degree_eq_natDegree (Xb_monic j).ne_zero, Xb_natDegree j hj]

theorem Xb_zero : Xb 0 = 1 := by
  unfold Xb
  rw [bitsOf_zero, prod_empty]

theorem xb_zero (x : Nat) : xb 0 x = 1 := by
  unfold xb
  rw [bitsOf_zero, prod_empty]

theorem not_mem_bitsOf (j m : Nat) (h : j.testBit m = false) : m ∉ bitsOf j := by
  rw [mem_bitsOf, h]
  simp

/-- Setting a clear bit `m` of `j` multiplies `X_j` by `W_m`. -/
theorem Xb_add_two_pow (j m : Nat) (hm : m < 16) (h : j.testBit m = false) :
    Xb (j + 2 ^ m) = Xb j * Wp m := by
  unfold Xb
  rw [add_two_pow j m h, bitsOf_xor_clear j m hm h, prod_insert (not_mem_bitsOf j m h), mul_comm]

theorem xb_add_two_pow (j m x : Nat) (hm : m < 16) (h : j.testBit m = false) :
    xb (j + 2 ^ m) x = xb j x * w (x >>> m) := by
  unfold xb
  rw [add_two_pow j m h, bitsOf_xor_clear j m hm h, prod_insert (not_mem_bitsOf j m h), mul_comm]

/-- The value of `X_j` at a point is a product of shifts of its coordinates. -/
theorem Xb_eval (j x : Nat) (hx : x < 65536) : eval (w x) (Xb j) = xb j x := by
  unfold Xb xb
  rw [eval_prod]
  apply prod_congr rfl
  intro i hi
  exact Wp_eval i x (by have := ((mem_bitsOf i j).mp hi).1; omega) hx

/-! ## Polynomials in the basis -/

/-- The polynomial with coefficients `c 0 .. c (n - 1)` in the basis `X_j`. -/
def nov (c : Nat → GF) (n : Nat) : GF[X] := ∑ j ∈ range n, C (c j) * Xb j

theorem nov_zero (c : Nat → GF) : nov c 0 = 0 := by
  unfold nov
  rw [range_zero, sum_empty]

theorem nov_succ (c : Nat → GF) (n : Nat) : nov c (n + 1) = nov c n + C (c n) * Xb n := by
  unfold nov
  rw [sum_range_succ]

theorem nov_congr (c c' : Nat → GF) (n : Nat) (h : ∀ j < n, c j = c' j) :
    nov c n = nov c' n := by
  unfold nov
  apply sum_congr rfl
  intro j hj
  rw [h j (mem_range.mp hj)]

theorem nov_add (c c' : Nat → GF) (n : Nat) :
    nov (fun j => c j + c' j) n = nov c n + nov c' n := by
  unfold nov
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [C_add, add_mul]

/-- Coefficients that vanish from `n` on do not contribute. -/
theorem nov_extend (c : Nat → GF) (n n' : Nat) (hn : n ≤ n')
    (h : ∀ j, n ≤ j → j < n' → c j = 0) : nov c n' = nov c n := by
  induction n' with
  | zero => rw [Nat.le_zero.mp hn]
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · rw [nov_succ, h k (by omega) (by omega), C_0, zero_mul, add_zero]
      exact ih (by omega) (fun j h1 h2 => h j h1 (by omega))
    · rw [show n = k + 1 by omega]

/-- A polynomial with `n` coefficients in the basis has degree below `n`. -/
theorem nov_degree_lt (c : Nat → GF) (n : Nat) (hn : n ≤ 65536) : (nov c n).degree < n := by
  induction n with
  | zero =>
    rw [nov_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  | succ n ih =>
    rw [nov_succ]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_trans (ih (by omega)) (by exact_mod_cast Nat.lt_succ_self n)
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      rw [Xb_degree n (by omega)]
      apply lt_of_le_of_lt (add_le_add degree_C_le le_rfl)
      rw [zero_add]
      exact_mod_cast Nat.lt_succ_self n

theorem nov_coeff_top (c : Nat → GF) (n : Nat) (hn : n < 65536) :
    (nov c (n + 1)).coeff n = c n := by
  rw [nov_succ, coeff_add, coeff_eq_zero_of_degree_lt (nov_degree_lt c n (by omega)), zero_add,
    coeff_C_mul]
  have := (Xb_monic n).coeff_natDegree
  rw [Xb_natDegree n hn] at this
  rw [this, mul_one]

/-- The coefficients in the basis are unique. -/
theorem nov_unique (c c' : Nat → GF) (n : Nat) (hn : n ≤ 65536) (h : nov c n = nov c' n) :
    ∀ j < n, c j = c' j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have htop : c n = c' n := by
      rw [← nov_coeff_top c n (by omega), h, nov_coeff_top c' n (by omega)]
    rw [nov_succ, nov_succ, htop] at h
    have := ih (by omega) (add_right_cancel h)
    intro j hj
    rcases Nat.lt_or_ge j n with h1 | h1
    · exact this j h1
    · rw [show j = n by omega, htop]

/-- Every polynomial of degree below `n` has coefficients in the basis. -/
theorem nov_exists (p : GF[X]) (n : Nat) (hn : n ≤ 65536) (hp : p.degree < n) :
    ∃ c : Nat → GF, p = nov c n := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    rw [nov_zero]
    apply degree_eq_bot.mp
    exact Nat.WithBot.lt_zero_iff.mp hp
  | succ n ih =>
    have hq : (p - C (p.coeff n) * Xb n).degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.eq_or_lt_of_le hm with h1 | h1
      · subst h1
        have := (Xb_monic n).coeff_natDegree
        rw [Xb_natDegree n (by omega)] at this
        rw [this, mul_one, sub_self]
      · have hx : (Xb n).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [Xb_natDegree n (by omega)]; exact h1)
        rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast h1)), hx,
          mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih _ (by omega) hq
    refine ⟨Function.update c n (p.coeff n), ?_⟩
    rw [nov_succ, Function.update_self,
      nov_congr (Function.update c n (p.coeff n)) c n
        (fun j hj => Function.update_of_ne (by omega) _ _), ← hc]
    ring

/-- The degree is below `n'` exactly when the coefficients from `n'` on vanish. -/
theorem nov_degree_lt_iff (c : Nat → GF) (n n' : Nat) (hn : n ≤ 65536) (h' : n' ≤ n) :
    (nov c n).degree < n' ↔ ∀ j, n' ≤ j → j < n → c j = 0 := by
  constructor
  · intro hd
    obtain ⟨c', hc'⟩ := nov_exists _ n' (by omega) hd
    have e : nov c n = nov (fun j => if j < n' then c' j else 0) n := by
      rw [hc', nov_extend _ n' n h' (fun j h1 _ => by simp only [Nat.not_lt.mpr h1, ↓reduceIte])]
      apply nov_congr
      intro j hj
      simp only [hj, ↓reduceIte]
    intro j h1 h2
    rw [nov_unique _ _ n hn e j h2]
    simp only [Nat.not_lt.mpr h1, ↓reduceIte]
  · intro h
    rw [nov_extend c n' n h' h]
    exact nov_degree_lt c n' (by omega)

/-! ## Values at points -/

/-- The value at the point `x` of the polynomial with coefficients `c 0 .. c (n - 1)`. -/
def novEval (c : Nat → GF) (n x : Nat) : GF := ∑ j ∈ range n, c j * xb j x

theorem nov_eval (c : Nat → GF) (n x : Nat) (hx : x < 65536) :
    eval (w x) (nov c n) = novEval c n x := by
  unfold nov novEval
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, Xb_eval j x hx]

theorem novEval_one (c : Nat → GF) (x : Nat) : novEval c 1 x = c 0 := by
  unfold novEval
  rw [sum_range_one, xb_zero, mul_one]

theorem novEval_congr (c c' : Nat → GF) (n x : Nat) (h : ∀ j < n, c j = c' j) :
    novEval c n x = novEval c' n x := by
  unfold novEval
  apply sum_congr rfl
  intro j hj
  rw [h j (mem_range.mp hj)]

theorem novEval_add (c c' : Nat → GF) (n x : Nat) :
    novEval (fun j => c j + c' j) n x = novEval c n x + novEval c' n x := by
  unfold novEval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [add_mul]

theorem novEval_smul (a : GF) (c : Nat → GF) (n x : Nat) :
    novEval (fun j => a * c j) n x = a * novEval c n x := by
  unfold novEval
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]

/-- Coefficients that vanish from `n` on do not contribute. -/
theorem novEval_extend (c : Nat → GF) (n n' x : Nat) (hn : n ≤ n')
    (h : ∀ j, n ≤ j → j < n' → c j = 0) : novEval c n' x = novEval c n x := by
  induction n' with
  | zero => rw [Nat.le_zero.mp hn]
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · unfold novEval at ih ⊢
      rw [sum_range_succ, h k (by omega) (by omega), zero_mul, add_zero]
      exact ih (by omega) (fun j h1 h2 => h j h1 (by omega))
    · rw [show n = k + 1 by omega]

/-- The values at `n` points determine the `n` coefficients. -/
theorem novEval_inj (c c' : Nat → GF) (n : Nat) (hn : n ≤ 65536) (S : Finset Nat)
    (hS : ∀ x ∈ S, x < 65536) (hcard : n ≤ S.card)
    (h : ∀ x ∈ S, novEval c n x = novEval c' n x) : ∀ j < n, c j = c' j := by
  apply nov_unique c c' n hn
  apply eq_of_eval_points _ _ n (nov_degree_lt c n hn) (nov_degree_lt c' n hn) S hS hcard
  intro x hx
  rw [nov_eval c n x (hS x hx), nov_eval c' n x (hS x hx), h x hx]

/-- The values on a block of `n` consecutive points determine the `n` coefficients. -/
theorem novEval_block_inj (c c' : Nat → GF) (n base : Nat) (hb : base + n ≤ 65536)
    (h : ∀ t < n, novEval c n (base + t) = novEval c' n (base + t)) : ∀ j < n, c j = c' j := by
  classical
  apply novEval_inj c c' n (by omega) ((range n).image (fun t => base + t))
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have := mem_range.mp ht
    omega
  · rw [card_image_of_injective _ (add_right_injective base), card_range]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact h t (mem_range.mp ht)

/-! ## Butterflies -/

/-- One layer of the transform at any point: the upper half of the coefficients folds into
the lower half with the value of `W_m` at the point. -/
theorem novEval_butterfly (c : Nat → GF) (m x : Nat) (hm : m < 16) :
    novEval c (2 ^ (m + 1)) x =
      novEval (fun j => c j + w (x >>> m) * c (j + 2 ^ m)) (2 ^ m) x := by
  unfold novEval
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_comm (2 ^ m) j,
    xb_add_two_pow j m x hm (Nat.testBit_lt_two_pow (mem_range.mp hj))]
  ring

theorem shift_block (base m t : Nat) (hb : 2 ^ (m + 1) ∣ base) (ht : t < 2 ^ m) :
    (base + t) >>> m = base >>> m ∧ (base + 2 ^ m + t) >>> m = base >>> m + 1 ∧
      (base >>> m) % 2 = 0 := by
  obtain ⟨k, rfl⟩ := hb
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have e : 2 ^ (m + 1) * k = 2 ^ m * (2 * k) := by rw [pow_succ, Nat.mul_assoc]
  have e0 : 2 ^ m * (2 * k) / 2 ^ m = 2 * k := Nat.mul_div_cancel_left _ hpos
  have e1 : (2 ^ m * (2 * k) + t) / 2 ^ m = 2 * k := by
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
  have e2 : (2 ^ m * (2 * k) + 2 ^ m + t) / 2 ^ m = 2 * k + 1 := by
    rw [show 2 ^ m * (2 * k) + 2 ^ m + t = 2 ^ m * (2 * k + 1) + t by ring,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, e0, e1]
  · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, e0, e2]
  · rw [Nat.shiftRight_eq_div_pow, e0]
    omega

/-- The butterfly on the lower half of a block: with `s` the value of `W_m` on that half,
coefficient `j` becomes `c j + s * c (j + 2^m)`. -/
theorem novEval_butterfly_lower (c : Nat → GF) (m base t : Nat) (hm : m < 16)
    (hb : 2 ^ (m + 1) ∣ base) (ht : t < 2 ^ m) :
    novEval c (2 ^ (m + 1)) (base + t) =
      novEval (fun j => c j + w (base >>> m) * c (j + 2 ^ m)) (2 ^ m) (base + t) := by
  rw [novEval_butterfly c m _ hm, (shift_block base m t hb ht).1]

/-- The butterfly on the upper half of a block, where `W_m` takes the value `s + 1`. -/
theorem novEval_butterfly_upper (c : Nat → GF) (m base t : Nat) (hm : m < 16)
    (hb : 2 ^ (m + 1) ∣ base) (ht : t < 2 ^ m) :
    novEval c (2 ^ (m + 1)) (base + 2 ^ m + t) =
      novEval (fun j => c j + (w (base >>> m) + 1) * c (j + 2 ^ m)) (2 ^ m)
        (base + 2 ^ m + t) := by
  have h := shift_block base m t hb ht
  rw [novEval_butterfly c m _ hm, h.2.1, w_succ_even _ h.2.2]

/-- The inverse butterfly: from the two folded coefficients `lo + s * hi` and
`lo + (s + 1) * hi`, their sum is `hi`, and adding `s * hi` to the first gives `lo`. -/
theorem butterfly_inverse (s lo hi : GF) :
    (lo + s * hi) + (lo + (s + 1) * hi) = hi ∧ (lo + s * hi) + s * hi = lo := by
  constructor
  · rw [show (lo + s * hi) + (lo + (s + 1) * hi) = (lo + lo) + (s * hi + s * hi) + hi by ring,
      add_self, add_self, zero_add, zero_add]
  · rw [add_assoc, add_self, add_zero]

end
end
end commonware_verification_reed_solomon.novel
