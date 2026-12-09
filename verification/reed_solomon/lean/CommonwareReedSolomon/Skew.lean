module
public import CommonwareReedSolomon.Algebra
public import CommonwareReedSolomon.Scalar

/-! # The skew table

What production's `fill_skew` writes: entry `j + 2^m - 1`, for `j` a multiple of `2^(m + 1)`, is
the logarithm of `j >> m`. Proves the claim `skew_holds_shifted_offsets`. Checked; nothing here is
trusted. -/

namespace commonware_verification_reed_solomon.skew
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
@[expose] public section

/-- The skew table. -/
abbrev SkewT := Array Std.U16 65535#usize

/-- The elements the generator carries from one layer to the next. -/
abbrev Basis := Array Std.U16 15#usize

/-- Entry `k` of an array of elements, as a number. -/
def aget {n : Std.Usize} (a : Array Std.U16 n) (k : Nat) : Nat := (a.val[k]!).val

theorem aget_lt {n : Std.Usize} (a : Array Std.U16 n) (k : Nat) : aget a k < 65536 := by
  unfold aget; scalar_tac

theorem aget_index {n : Std.Usize} (a : Array Std.U16 n) (i : Std.Usize)
    (h : i.val < a.val.length) : (a.val[i.val]).val = aget a i.val := by
  simp [aget, List.getElem?_eq_getElem h]

theorem aget_set {n : Std.Usize} (a : Array Std.U16 n) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (hi : i.val < n.val) : aget (a.set i x) k = if k = i.val then x.val else aget a k := by
  unfold aget
  have hlen : a.val.length = n.val := by simp
  by_cases h : k = i.val
  · subst h; simp [hi, hlen]
  · simp [h]

theorem shl_usize (n : Nat) (hn : n ≤ 16) : 1 <<< n % Usize.size = 2 ^ n := by
  have := usize_size_ge
  have : 2 ^ n ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hn
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- The index of the coefficient of layer `m` for block `q`. -/
def idx (m q : Nat) : Nat := 2 * (2 ^ m * q) + (2 ^ m - 1)

theorem idx_inj (m q q' : Nat) (h : idx m q = idx m q') : q = q' := by
  unfold idx at h
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ m by positivity) (by omega)

/-- Different layers occupy different entries. -/
theorem idx_lt_ne (m m' q q' : Nat) (h : m < m') : idx m q ≠ idx m' q' := by
  intro e
  unfold idx at e
  obtain ⟨d, rfl⟩ : ∃ d, m' = m + d + 1 := ⟨m' - m - 1, by omega⟩
  have hA : 0 < 2 ^ m := by positivity
  have hB : 2 ^ (m + d + 1) = 2 ^ m * (2 * 2 ^ d) := by rw [pow_succ, pow_add]; ring
  have hB0 : 0 < 2 ^ m * (2 * 2 ^ d) := by positivity
  rw [hB] at e
  generalize 2 ^ m = A at *
  generalize 2 ^ d = D at *
  have e1 : 2 * (A * q) + A = 2 * (A * (2 * D) * q') + A * (2 * D) := by omega
  have e2 : A * (2 * q + 1) = A * (2 * (D * (2 * q' + 1))) := by
    calc A * (2 * q + 1) = 2 * (A * q) + A := by ring
      _ = 2 * (A * (2 * D) * q') + A * (2 * D) := e1
      _ = A * (2 * (D * (2 * q' + 1))) := by ring
  have := Nat.eq_of_mul_eq_mul_left hA e2
  omega

theorem idx_ne (m m' q q' : Nat) (h : m ≠ m') : idx m q ≠ idx m' q' := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact idx_lt_ne m m' q q' h
  · exact fun e => idx_lt_ne m' m q' q h e.symm

/-- The first `n` coefficients of layer `m` are written, as elements, and the entries of the
other layers are those of `a0`. -/
def Upto (m n : Nat) (a0 a : SkewT) : Prop :=
  (∀ q < n, aget a (idx m q) = 2 * q) ∧ ∀ k, (∀ q, k ≠ idx m q) → aget a k = aget a0 k

theorem fill_skew_layer_loop0_loop0.spec (skew : SkewT) (basis : Basis)
    (step i s j : Std.Usize) (a0 : SkewT) (m d t : Nat) (hmd : m + d < 15)
    (hi : i.val = m + d) (hstep : step.val = 2 * 2 ^ m) (hs : s.val = 2 * (2 ^ m * 2 ^ d))
    (ht : t ≤ 2 ^ d) (hj : j.val = idx m t) (hb : aget basis i.val = 2 * 2 ^ d)
    (hinv : Upto m (2 ^ d + t) a0 skew) :
    engine.field.fill_skew_layer_loop0_loop0 skew basis step i s j ⦃ r =>
      Upto m (2 * 2 ^ d) a0 r ⦄ := by
  unfold engine.field.fill_skew_layer_loop0_loop0
  have hA : 0 < 2 ^ m := by positivity
  have hD : 0 < 2 ^ d := by positivity
  have hAD : 2 ^ m * 2 ^ d ≤ 16384 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (show m + d ≤ 14 by omega)
  have hAt : 2 ^ m * t ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht
  have hj' := hj
  unfold idx at hj'
  split
  · rename_i hlt
    have hlt' : j.val < s.val := by scalar_tac
    have ht' : t < 2 ^ d := by
      by_contra hc
      have : t = 2 ^ d := by omega
      rw [this] at hj'
      omega
    have hAt1 : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht'
    rw [Nat.mul_add, Nat.mul_one] at hAt1
    have hjs : j.val + s.val < 65535 := by omega
    have hilt : i.val < 15 := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    have h3 : i3.val = idx m (2 ^ d + t) := by
      unfold idx
      rw [hi3, Nat.mul_add]
      omega
    have h4 : i4.val = 2 * (2 ^ d + t) := by
      rw [hi4, UScalar.val_xor, hi1, aget_index _ _ (by scalar_tac), hj,
        hinv.1 t (by omega), hi2, aget_index _ _ (by scalar_tac), hb]
      have e : 2 ^ (d + 1) * 1 = 2 * 2 ^ d := by rw [pow_succ]; omega
      have := xor_disjoint (2 * t) 1 (d + 1) (by omega)
      rw [e] at this
      omega
    have h3lt : i3.val < 65535 := by omega
    refine fill_skew_layer_loop0_loop0.spec a basis step i s j1 a0 m d (t + 1) hmd hi hstep hs
      ht' ?_ hb ?_
    · unfold idx
      rw [hj1, hj', hstep, Nat.mul_add]
      omega
    · constructor
      · intro q hq
        rw [ha, aget_set _ _ _ _ h3lt, h3]
        by_cases hq' : q = 2 ^ d + t
        · subst hq'
          simp only [ite_true]
          exact h4
        · have : idx m q ≠ idx m (2 ^ d + t) := fun e => hq' (idx_inj _ _ _ e)
          simp only [this, ite_false]
          exact hinv.1 q (by omega)
      · intro k hk
        rw [ha, aget_set _ _ _ _ h3lt, h3]
        simp only [hk (2 ^ d + t), ite_false]
        exact hinv.2 k hk
  · rename_i hge
    have hge' : ¬ j.val < s.val := by scalar_tac
    have : t = 2 ^ d := by
      by_contra hc
      have ht' : t < 2 ^ d := by omega
      have hAt1 : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_left _ ht'
      rw [Nat.mul_add, Nat.mul_one] at hAt1
      omega
    rw [this] at hinv
    simp only [WP.spec_ok]
    rw [Nat.two_mul]
    exact hinv
termination_by s.val - j.val
decreasing_by scalar_decr_tac

theorem fill_skew_layer_loop0.spec (skew : SkewT) (basis : Basis) (m step i : Std.Usize)
    (a0 : SkewT) (d : Nat) (hm : m.val + d ≤ 15) (hi : i.val = m.val + d)
    (hstep : step.val = 2 * 2 ^ m.val)
    (hb : ∀ k, m.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val))
    (hinv : Upto m.val (2 ^ d) a0 skew) :
    engine.field.fill_skew_layer_loop0 skew basis m step i ⦃ r =>
      Upto m.val (2 ^ (15 - m.val)) a0 r ⦄ := by
  unfold engine.field.fill_skew_layer_loop0
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  have hA : 0 < 2 ^ m.val := by positivity
  step as ⟨i1, hi1⟩
  split
  · have hlt : i.val < 15 := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    have h3 : i3.val = 2 ^ m.val := by rw [hi3, shl_usize _ (by omega)]
    step as ⟨j, hj⟩
    have hs' : s.val = 2 * (2 ^ m.val * 2 ^ d) := by
      rw [hs, shl_usize _ (by scalar_tac), hi2, hi, pow_succ, pow_add]
      ring
    have hj' : j.val = idx m.val 0 := by
      unfold idx
      rw [hj, h3]
      simp
    have hbi : aget basis i.val = 2 * 2 ^ d := by
      rw [hb _ (by omega) hlt, hi, Nat.add_sub_cancel_left]
    step with fill_skew_layer_loop0_loop0.spec skew basis step i s j a0 m.val d 0 (by omega) hi
      hstep hs' (by omega) hj' hbi (by simpa using hinv) as ⟨skew1, h1⟩
    step as ⟨i4, hi4⟩
    exact fill_skew_layer_loop0.spec skew1 basis m step i4 a0 (d + 1) (by omega) (by scalar_tac)
      hstep hb (by rw [pow_succ, Nat.mul_comm]; exact h1)
  · have : d = 15 - m.val := by scalar_tac
    subst this
    simp only [WP.spec_ok]
    exact hinv
termination_by 15 - i.val
decreasing_by scalar_decr_tac

@[step] theorem fill_skew_layer.spec (skew : SkewT) (basis : Basis) (m : Std.Usize)
    (hm : m.val < 15) (hb : ∀ k, m.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val)) :
    engine.field.fill_skew_layer skew basis m ⦃ r =>
      Upto m.val (2 ^ (15 - m.val)) skew r ⦄ := by
  unfold engine.field.fill_skew_layer
  have hnb := numBits_ge
  have hA : 0 < 2 ^ m.val := by positivity
  have hA' : 2 ^ m.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.reducePow] at hA'
  step as ⟨i, hi⟩
  step as ⟨step, hstep⟩
  step as ⟨i1, hi1⟩
  have h1 : i1.val = 2 ^ m.val := by rw [hi1, shl_usize _ (by omega)]
  step as ⟨i2, hi2⟩
  have h2lt : i2.val < 65535 := by omega
  step as ⟨a, ha⟩
  have h2 : i2.val = idx m.val 0 := by
    unfold idx
    rw [hi2, h1]
    simp
  refine fill_skew_layer_loop0.spec a basis m step m skew 0 (by omega) (by simp) ?_ hb ?_
  · rw [hstep, shl_usize _ (by scalar_tac), hi, pow_succ]
    omega
  · constructor
    · intro q hq
      have : q = 0 := by simpa using hq
      subst this
      rw [ha, aget_set _ _ _ _ h2lt, h2]
      simp
    · intro k hk
      rw [ha, aget_set _ _ _ _ h2lt, h2]
      simp only [hk 0, ite_false]

theorem shl_u16 (n : Nat) (hn : n < 16) : 1 <<< n % U16.size = 2 ^ n := by
  have : U16.size = 65536 := by scalar_tac
  rw [this, Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hn) (by decide)

theorem fill_skew_basis_loop.spec (basis : Basis) (i : Std.Usize) (hi : i.val ≤ 15)
    (hinv : ∀ k < i.val, aget basis k = 2 * 2 ^ k) :
    engine.field.fill_skew_basis_loop basis i ⦃ r => ∀ k < 15, aget r k = 2 * 2 ^ k ⦄ := by
  unfold engine.field.fill_skew_basis_loop
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step as ⟨i1, hi1⟩
  split
  · have hlt : i.val < 15 := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    have h3 : i3.val = 2 * 2 ^ i.val := by
      rw [hi3, shl_u16 _ (by scalar_tac), hi2, pow_succ]
      omega
    refine fill_skew_basis_loop.spec a i2 (by scalar_tac) ?_
    intro k hk
    rw [ha, aget_set _ _ _ _ hlt]
    by_cases hk' : k = i.val
    · simp only [hk', ite_true]
      exact h3
    · simp only [hk', ite_false]
      exact hinv k (by scalar_tac)
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 15 - i.val
decreasing_by scalar_decr_tac

@[step] theorem fill_skew_basis.spec (basis : Basis) :
    engine.field.fill_skew_basis basis ⦃ r => ∀ k < 15, aget r k = 2 * 2 ^ k ⦄ := by
  unfold engine.field.fill_skew_basis
  exact fill_skew_basis_loop.spec basis 0#usize (by simp) (by simp)

theorem xor_one_even (p : Nat) : (2 * p) ^^^ 1 = 2 * p + 1 := by
  have := xor_disjoint 1 p 1 (by decide)
  rw [Nat.pow_one] at this
  rw [Nat.xor_comm]
  exact this

theorem advance_skew_basis_loop.spec (basis : Basis) (m : Std.Usize) (exp log : Table)
    (i : Std.Usize) (h : TableSpec exp log) (hmi : m.val < i.val) (hi : i.val ≤ 15)
    (hm : aget basis m.val = 65535)
    (htodo : ∀ k, i.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val))
    (hdone : ∀ k, m.val < k → k < i.val → aget basis k = 2 * 2 ^ (k - (m.val + 1))) :
    engine.field.advance_skew_basis_loop basis m exp log i ⦃ r =>
      ∀ k, m.val < k → k < 15 → aget r k = 2 * 2 ^ (k - (m.val + 1)) ⦄ := by
  unfold engine.field.advance_skew_basis_loop
  simp only [engine.field.GF_BITS]
  step as ⟨i1, hi1⟩
  split
  · have hlt : i.val < 15 := by scalar_tac
    obtain ⟨e, he⟩ : ∃ e, i.val - m.val = e + 1 := ⟨i.val - m.val - 1, by omega⟩
    have hP : 2 ^ e ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.reducePow] at hP
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨sum, hsum⟩
    step as ⟨i7, hi7⟩
    step as ⟨a, ha⟩
    step as ⟨i8, hi8⟩
    refine advance_skew_basis_loop.spec a m exp log i8 h (by omega) (by omega) ?_ ?_ ?_
    · rw [ha, aget_set _ _ _ _ hlt]
      have : m.val ≠ i.val := by omega
      simp only [this, ite_false]
      exact hm
    · intro k hk1 hk2
      rw [ha, aget_set _ _ _ _ hlt]
      have : k ≠ i.val := by omega
      simp only [this, ite_false]
      exact htodo k (by omega) hk2
    · intro k hk1 hk2
      rw [ha, aget_set _ _ _ _ hlt]
      by_cases hk' : k = i.val
      · simp only [hk', ite_true]
        have h2 : i2.val = 2 * (2 * 2 ^ e) := by
          rw [hi2, aget_index _ _ (by scalar_tac), htodo _ (Nat.le_refl _) hlt, he, pow_succ]
          omega
        have h3 : i3.val = 2 * (2 * 2 ^ e) + 1 := by
          rw [hi3, UScalar.val_xor, h2]
          exact xor_one_even _
        have h5 : i5.val = get log (2 * (2 * 2 ^ e) + 1) := by
          rw [hi5, get_index _ _ (by scalar_tac), hi4, U16.cast_Usize_val_eq, h3]
        have h6 : i6.val = 65535 := by rw [hi6, aget_index _ _ (by scalar_tac), hm]
        have : i.val - (m.val + 1) = e := by omega
        rw [this, hi7, fmul_congr _ sum.val i5.val (by rw [hsum, h6]; omega), h5,
          fmul_log exp log h _ _ (by omega) (by omega), h2, ← xor_one_even,
          gmul_xor_one _ (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      · simp only [hk', ite_false]
        exact hdone k hk1 (by omega)
  · simp only [WP.spec_ok]
    intro k hk1 hk2
    exact hdone k hk1 (by scalar_tac)
termination_by 15 - i.val
decreasing_by scalar_decr_tac

@[step] theorem advance_skew_basis.spec (basis : Basis) (m : Std.Usize) (exp log : Table)
    (h : TableSpec exp log) (hm : m.val < 15)
    (hb : ∀ k, m.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val)) :
    engine.field.advance_skew_basis basis m exp log ⦃ r =>
      ∀ k, m.val < k → k < 15 → aget r k = 2 * 2 ^ (k - (m.val + 1)) ⦄ := by
  unfold engine.field.advance_skew_basis
  simp only [engine.field.GF_MODULUS]
  step as ⟨i, hi⟩
  have h0 : i.val = 2 := by
    rw [hi, aget_index _ _ (by scalar_tac), hb _ (Nat.le_refl _) hm, Nat.sub_self]
    rfl
  step as ⟨i1, hi1⟩
  have h1 : i1.val = 3 := by
    rw [hi1, UScalar.val_xor, h0]
    rfl
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨product, hp⟩
  have hp' : product.val = 1 := by
    rw [hp, hi3, get_index _ _ (by scalar_tac), hi2, U16.cast_Usize_val_eq, h1, h0,
      fmul_log exp log h _ _ (by decide) (by decide)]
    exact gmul_xor_one 2 (by decide)
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have h5 : i5.val = 0 := by
    rw [hi5, get_index _ _ (by scalar_tac), hi4, U16.cast_Usize_val_eq, hp', log_one exp log h]
  step as ⟨i6, hi6⟩
  step as ⟨a, ha⟩
  step as ⟨i7, hi7⟩
  refine advance_skew_basis_loop.spec a m exp log i7 h (by scalar_tac) (by scalar_tac) ?_ ?_ ?_
  · rw [ha, aget_set _ _ _ _ hm]
    simp only [ite_true]
    scalar_tac
  · intro k hk1 hk2
    rw [ha, aget_set _ _ _ _ hm]
    have : k ≠ m.val := by scalar_tac
    simp only [this, ite_false]
    exact hb k (by scalar_tac) hk2
  · intro k hk1 hk2
    scalar_tac

/-- Layer `m` holds its coefficients, as elements. -/
def Layer (m : Nat) (a : SkewT) : Prop := ∀ q < 2 ^ (15 - m), aget a (idx m q) = 2 * q

theorem fill_skew_loop.spec (skew : SkewT) (exp log : Table) (basis : Basis) (m : Std.Usize)
    (a0 : SkewT) (h : TableSpec exp log) (hm : m.val ≤ 15)
    (hb : ∀ k, m.val ≤ k → k < 15 → aget basis k = 2 * 2 ^ (k - m.val))
    (hdone : ∀ n < m.val, Layer n skew)
    (hframe : ∀ k, (∀ n q, n < 15 → k ≠ idx n q) → aget skew k = aget a0 k) :
    engine.field.fill_skew_loop skew exp log basis m ⦃ r =>
      (∀ n < 15, Layer n r) ∧
      ∀ k, (∀ n q, n < 15 → k ≠ idx n q) → aget r k = aget a0 k ⦄ := by
  unfold engine.field.fill_skew_loop
  simp only [engine.field.GF_BITS]
  step as ⟨i, hi⟩
  split
  · have hlt : m.val < 15 := by scalar_tac
    step with fill_skew_layer.spec skew basis m hlt hb as ⟨skew1, h1⟩
    step with advance_skew_basis.spec basis m exp log h hlt hb as ⟨basis1, hb1⟩
    step as ⟨m1, hm1⟩
    have hm1' : m1.val = m.val + 1 := by scalar_tac
    refine fill_skew_loop.spec skew1 exp log basis1 m1 a0 h (by omega) ?_ ?_ ?_
    · rw [hm1']
      intro k hk1 hk2
      exact hb1 k (by omega) hk2
    · rw [hm1']
      intro n hn
      by_cases hn' : n = m.val
      · subst hn'
        exact h1.1
      · intro q hq
        rw [h1.2 _ (fun q' => idx_ne n m.val q q' hn')]
        exact hdone n (by omega) q hq
    · intro k hk
      rw [h1.2 k (fun q => hk m.val q hlt)]
      exact hframe k hk
  · have : m.val = 15 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun n hn => hdone n (by omega), hframe⟩
termination_by 15 - m.val
decreasing_by scalar_decr_tac

theorem fill_skew_logarithms_loop.spec (skew : SkewT) (log : Table) (i : Std.Usize)
    (s0 : SkewT) (hi : i.val ≤ 65535) (hdone : ∀ k < i.val, aget skew k = get log (aget s0 k))
    (htodo : ∀ k, i.val ≤ k → k < 65535 → aget skew k = aget s0 k) :
    engine.field.fill_skew_logarithms_loop skew log i ⦃ r =>
      ∀ k < 65535, aget r k = get log (aget s0 k) ⦄ := by
  unfold engine.field.fill_skew_logarithms_loop
  simp only [engine.field.GF_MODULUS]
  step as ⟨i1, hi1⟩
  have h1 : i1.val = 65535 := by rw [hi1]; simp
  split
  · have hlt : i.val < 65535 := by scalar_tac
    step as ⟨element, hel⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    step as ⟨i4, hi4⟩
    have h3 : i3.val = get log (aget s0 i.val) := by
      rw [hi3, get_index _ _ (by scalar_tac), hi2, U16.cast_Usize_val_eq, hel,
        aget_index _ _ (by scalar_tac), htodo _ (Nat.le_refl _) hlt]
    refine fill_skew_logarithms_loop.spec a log i4 s0 (by scalar_tac) ?_ ?_
    · intro k hk
      rw [ha, aget_set _ _ _ _ hlt]
      by_cases hk' : k = i.val
      · simp only [hk', ite_true]
        exact h3
      · simp only [hk', ite_false]
        exact hdone k (by scalar_tac)
    · intro k hk1 hk2
      rw [ha, aget_set _ _ _ _ hlt]
      have : k ≠ i.val := by scalar_tac
      simp only [this, ite_false]
      exact htodo k (by scalar_tac) hk2
  · simp only [WP.spec_ok]
    intro k hk
    exact hdone k (by scalar_tac)
termination_by 65535 - i.val
decreasing_by scalar_decr_tac

@[step] theorem fill_skew_logarithms.spec (skew : SkewT) (log : Table) :
    engine.field.fill_skew_logarithms skew log ⦃ r =>
      ∀ k < 65535, aget r k = get log (aget skew k) ⦄ := by
  unfold engine.field.fill_skew_logarithms
  exact fill_skew_logarithms_loop.spec skew log 0#usize skew (by simp) (by simp)
    (fun _ _ _ => rfl)

theorem idx_lt (m q : Nat) (hm : m ≤ 15) (hq : q < 2 ^ (15 - m)) : idx m q < 65535 := by
  unfold idx
  have hA : 0 < 2 ^ m := by positivity
  have e : 2 ^ m * 2 ^ (15 - m) = 32768 := by
    rw [← pow_add, show m + (15 - m) = 15 by omega]
    rfl
  have h1 : 2 ^ m * (q + 1) ≤ 2 ^ m * 2 ^ (15 - m) := Nat.mul_le_mul_left _ hq
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

/-- What `fill_skew` writes on a table whose entry `GF_ORDER / 2 - 1` is zero: entry
`idx m q` is the logarithm of `2 q`. -/
@[step] theorem fill_skew.spec (skew : SkewT) (exp log : Table) (h : TableSpec exp log)
    (h0 : aget skew 32767 = 0) :
    engine.field.fill_skew skew exp log ⦃ r =>
      ∀ m ≤ 15, ∀ q < 2 ^ (15 - m), aget r (idx m q) = get log (2 * q) ⦄ := by
  unfold engine.field.fill_skew
  step as ⟨basis1, hb1⟩
  step with fill_skew_loop.spec skew exp log basis1 0#usize skew h (by simp)
    (fun k _ hk => hb1 k hk) (by simp) (fun _ _ => rfl) as ⟨skew1, hl, hf⟩
  step as ⟨r, hr⟩
  rename_i m hm q hq
  rw [hr _ (idx_lt m q hm hq)]
  congr 1
  by_cases hm' : m = 15
  · subst hm'
    have : q = 0 := by simpa using hq
    subst this
    have e : idx 15 0 = 32767 := by decide
    rw [e, hf 32767 (fun n q hn => by rw [← e]; exact idx_ne 15 n 0 q (by omega)), h0]
  · exact hl m (by omega) q hq

theorem aget_repeat (n : Std.Usize) (k : Nat) : aget (Array.repeat n 0#u16) k = 0 := by
  unfold aget
  by_cases hk : k < n.val
  · simp [Array.repeat, hk]
  · simp [Array.repeat, hk]

@[step] theorem harness_skew.spec (t : formal.environment.harness.Tables) (h : TableSpec t.exp t.log) :
    formal.environment.harness.skew t ⦃ r =>
      ∀ m ≤ 15, ∀ q < 2 ^ (15 - m), aget r (idx m q) = get t.log (2 * q) ⦄ := by
  unfold formal.environment.harness.skew
  exact fill_skew.spec _ _ _ h (aget_repeat _ _)

theorem skew_holds_shifted_offsets_true (input : formal.claims.inputs.SkewHoldsShiftedOffsets) :
    formal.claims.skew_holds_shifted_offsets input = RustM.ok true := by
  obtain ⟨m, j⟩ := input
  apply ok_true
  unfold formal.claims.skew_holds_shifted_offsets
  simp only []
  simp only [engine.field.GF_BITS, engine.field.GF_ORDER, engine.field.GF_MODULUS]
  have hnb := numBits_ge
  split
  · step*
  split
  · step*
  have hm : m.val < 16 := by scalar_tac
  have hj : j.val < 65536 := by scalar_tac
  have hA : 0 < 2 ^ m.val := by positivity
  have hA' : 2 ^ m.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.reducePow] at hA'
  step as ⟨width, hw⟩
  have hw' : width.val = 2 ^ m.val := by rw [hw, shl_usize _ (by omega)]
  step as ⟨i, hi⟩
  step as ⟨index, hindex⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  · step*
  step as ⟨i3, hi3⟩
  split
  · step*
  step as ⟨tables, ht⟩
  step as ⟨skew, hsk⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have h2 : i2.val = 0 := by
    have hz : ¬ (i2 != 0#usize) = true := by assumption
    simp at hz
    rw [hz]
  have hidx : index.val < 65535 := by
    have hge : ¬ index ≥ i3 := by assumption
    have h3 : i3.val = 65535 := by rw [hi3]; simp
    scalar_tac
  have hmod : j.val % (2 * 2 ^ m.val) = 0 := by rw [← hw', ← hi1, ← hi2, h2]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hj2 : j.val = 2 * (2 ^ m.val * q) := by rw [hq, Nat.mul_assoc]
  have hj3 : j.val = 2 ^ m.val * (2 * q) := by rw [hq]; ring
  have hq' : q < 2 ^ (15 - m.val) := by
    by_contra hc
    have hle : 2 ^ m.val * 2 ^ (15 - m.val) ≤ 2 ^ m.val * q := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_add, show m.val + (15 - m.val) = 15 by omega] at hle
    simp only [Nat.reducePow] at hle
    omega
  have hix : index.val = idx m.val q := by
    unfold idx
    omega
  have h5 : i5.val = 2 * q := by
    rw [hi5, Nat.shiftRight_eq_div_pow, hj3, Nat.mul_div_cancel_left _ hA]
  have hb5 : i5.val < 65536 := by
    have := Nat.shiftRight_le j.val m.val
    omega
  step as ⟨i6, hi6⟩
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  rw [hi4, aget_index _ _ (by scalar_tac), hix, hsk _ (by omega) q hq', hi6,
    get_index _ _ (by scalar_tac), h5]

end
end commonware_verification_reed_solomon.skew
