module
public import CommonwareReedSolomon.Tables

/-! # The field claims

Proves the claims of `cryptography/src/reed_solomon/formal/claims.rs` about the tables and
`mul`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.field
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables
@[expose] public section

@[step] theorem tables.spec :
    engine.field.new_exp_log ⦃ t => TableSpec t.exp t.log ⦄ := by
  unfold engine.field.new_exp_log
  step as ⟨e, l, h⟩
  exact h

@[step] theorem add_mod.spec (x y : Std.U16) :
    engine.field.add_mod x y ⦃ r => r.val % 65535 = (x.val + y.val) % 65535 ⦄ := by
  unfold engine.field.add_mod
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step*
  have hx : x.val < 65536 := by scalar_tac
  have hy : y.val < 65536 := by scalar_tac
  rw [UScalar.cast_val_eq, i3_post, i2_post, sum_post, i_post, i1_post, U16.cast_U32_val_eq,
    U16.cast_U32_val_eq, Nat.shiftRight_eq_div_pow]
  change (_ % 2 ^ 16) % 65535 = _
  simp only [Nat.reducePow]
  have hs : x.val + y.val ≤ 131070 := by omega
  generalize x.val + y.val = s at hs ⊢
  by_cases h : s < 65536
  · have : s / 65536 = 0 := by omega
    rw [this]; omega
  · have : s / 65536 = 1 := by omega
    rw [this]; omega

/-- The element `a` times `x^n`, in Cantor coordinates. -/
def fmul (a n : Nat) : Nat := ofPoly (tx^[n] (toPoly a))

theorem toPoly_fmul (a n : Nat) : toPoly (fmul a n) = tx^[n] (toPoly a) :=
  toPoly_ofPoly _ (tx_iter_lt n _ (toPoly_lt a))

theorem fmul_lt (a n : Nat) : fmul a n < 65536 := ofPoly_lt _

theorem fmul_xor (a b n : Nat) : fmul (a ^^^ b) n = fmul a n ^^^ fmul b n := by
  simp only [fmul, toPoly_xor, tx_iter_xor, ofPoly_xor]

/-- Powers of `x` repeat with period `GF_MODULUS` on every polynomial. -/
theorem tx_iter_mod (p n : Nat) (hp : p < 65536) : tx^[n % 65535] p = tx^[n] p := by
  by_cases h0 : p = 0
  · subst h0; rw [tx_iter_zero, tx_iter_zero]
  · obtain ⟨j, _, rfl⟩ := pw_surj p h0 hp
    have e : ∀ m, tx^[m] (pw j) = pw (m + j) := fun m => by
      rw [pw, pw, Function.iterate_add_apply]
    rw [e, e, ← pw_mod (n + j), ← pw_mod (n % 65535 + j)]
    congr 1
    omega

theorem tx_iter_congr (p m n : Nat) (hp : p < 65536) (h : m % 65535 = n % 65535) :
    tx^[m] p = tx^[n] p := by
  rw [← tx_iter_mod p m hp, ← tx_iter_mod p n hp, h]

theorem u16_lt (x : Std.U16) : x.val < 65536 := by scalar_tac

@[step] theorem mul.spec (x log_m : Std.U16) (exp log : Table) (h : TableSpec exp log) :
    engine.field.mul x log_m exp log ⦃ r => r.val = fmul x.val log_m.val ⦄ := by
  unfold engine.field.mul
  step*
  · have hx : x = 0#u16 := by assumption
    subst hx
    simp [fmul, toPoly_zero, tx_iter_zero, ofPoly_zero]
  · have hx : ¬ x = 0#u16 := by assumption
    have hx0 : x.val ≠ 0 := by
      intro e; apply hx; apply UScalar.eq_of_val_eq; simpa using e
    have hxlt := u16_lt x
    have hi1 : i1.val = get log x.val := by
      rw [i1_post, get_index _ _ (by scalar_tac), i_post, U16.cast_Usize_val_eq]
    have hr : r.val = get exp i2.val := by
      rw [r_post, get_index _ _ (by scalar_tac), i3_post, U16.cast_Usize_val_eq]
    have h1 : toPoly r.val = tx^[log_m.val] (toPoly x.val) := by
      rw [hr, h.exp_pw _ (u16_lt i2), ← pw_mod, i2_post, pw_mod, hi1, pw, Nat.add_comm,
        Function.iterate_add_apply]
      change tx^[_] (pw _) = _
      rw [h.log_pw _ hx0 hxlt]
    rw [fmul, ← h1, ofPoly_toPoly _ (u16_lt r)]

/-- Two elements are equal or their polynomials differ. -/
theorem independent.spec (a b : Std.U16) :
    (if a = b then RustM.ok true else do
      let i ← formal.environment.model.reference.cantor_to_polynomial a
      let i1 ← formal.environment.model.reference.cantor_to_polynomial b
      RustM.ok (i != i1)) ⦃ r => r = true ⦄ := by
  split
  · simp
  · rename_i hne
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    simp only [bne_iff_ne, ne_eq]
    intro e
    apply hne
    apply UScalar.eq_of_val_eq
    apply toPoly_inj _ _ (u16_lt a) (u16_lt b)
    rw [← i_post, ← i1_post, e]

/-- Squaring an element through its own logarithm. -/
theorem fmul_self (exp log : Table) (h : TableSpec exp log) (a : Nat) (h0 : a ≠ 0)
    (ha : a < 65536) : fmul a (get log a) = ofPoly (pmul (toPoly a) (toPoly a)) := by
  rw [fmul, ← pmul_pw _ _ (toPoly_lt a), h.log_pw a h0 ha]

/-- `b_i^2 + b_i = b_(i-1)` for the Cantor basis. -/
theorem cantor_square : ∀ i < 16, i ≠ 0 →
    ofPoly (pmul (toPoly (2 ^ i)) (toPoly (2 ^ i))) ^^^ 2 ^ i = 2 ^ (i - 1) := by
  decide +kernel

theorem cantor_basis_is_cantor_true (input : formal.claims.inputs.CantorBasisIsCantor) :
    formal.claims.cantor_basis_is_cantor input = RustM.ok true := by
  obtain ⟨a, b, idx⟩ := input
  apply ok_true
  unfold formal.claims.cantor_basis_is_cantor
  simp only []
  simp only [engine.field.GF_BITS]
  step with independent.spec a b as ⟨independent, hind⟩
  subst hind
  simp only [↓reduceIte]
  have shl : ∀ n < 16, 1 <<< n % U16.size = 2 ^ n := by
    intro n hn
    have : U16.size = 65536 := by scalar_tac
    rw [this, Nat.shiftLeft_eq, Nat.one_mul]
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hn) (by decide)
  step*
  · simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    rw [i_post]
    unfold engine.field.CANTOR_BASIS
    rfl
  · have hi : idx.val < 16 := by scalar_tac
    have hi0 : idx.val ≠ 0 := by scalar_tac
    have hb : basis.val = 2 ^ idx.val := by rw [basis_post, shl _ hi]
    have hblt : (2 : Nat) ^ idx.val < 65536 :=
      Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi) (by decide)
    have h2 : i1.val = get tables.log (2 ^ idx.val) := by
      rw [i1_post, get_eq, i_post, U16.cast_Usize_val_eq, hb]
    simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    rw [i2_post, UScalar.val_xor, square_post, h2, hb,
      fmul_self _ _ tables_post _ (by positivity) hblt, i4_post, shl _ (by omega), i3_post]
    exact cantor_square idx.val hi hi0

theorem exp_is_power_of_x_true (input : formal.claims.inputs.ExpIsPowerOfX) :
    formal.claims.exp_is_power_of_x input = RustM.ok true := by
  obtain ⟨e⟩ := input
  apply ok_true
  unfold formal.claims.exp_is_power_of_x
  simp only []
  step*
  · simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    rw [i1_post, i_post, get_eq, tables_post.exp_pw 0 (by decide)]
    rfl
  · simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    have he := u16_lt e
    have h3 : i3.val = e.val := by rw [i3_post]; simp
    have h1 : i1.val = e.val - 1 := by rw [i1_post]; simp [i_post]
    rw [i5_post, i4_post, get_eq, h3, tables_post.exp_pw _ he, i6_post, previous_post, i2_post,
      get_eq, h1, tables_post.exp_pw _ (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, e.val = k + 1 := ⟨e.val - 1, by omega⟩
    rw [hk, pw_succ]
    rfl

theorem log_inverts_exp_true (input : formal.claims.inputs.LogInvertsExp) :
    formal.claims.log_inverts_exp input = RustM.ok true := by
  obtain ⟨e⟩ := input
  apply ok_true
  unfold formal.claims.log_inverts_exp
  simp only []
  simp only [engine.field.GF_MODULUS]
  step*
  · simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    apply toPoly_inj _ _ (u16_lt _) (u16_lt _)
    have hi : i.val = 65535 := by rw [i_post]; simp
    rw [i1_post, get_eq, hi, tables_post.exp_pw _ (by decide), i2_post, get_eq,
      tables_post.exp_pw 0 (by decide), pw_modulus]
    rfl
  · have hne : ¬ e = 65535#u16 := by assumption
    have he : e.val < 65535 := by
      have := u16_lt e
      have : e.val ≠ 65535 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
      omega
    simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    have hi : i.val = e.val := by rw [i_post]; simp
    have hv : toPoly i1.val = pw e.val := by
      rw [i1_post, get_eq, hi, tables_post.exp_pw _ (by omega)]
    have hv0 : i1.val ≠ 0 := by
      intro h0; rw [h0, toPoly_zero] at hv; exact pw_ne_zero _ hv.symm
    have h3 : i3.val = get tables.log i1.val := by
      rw [i3_post, get_eq, i2_post]; simp
    rw [h3]
    apply pw_inj _ _ (tables_post.log_lt _ hv0 (u16_lt _)) he
    rw [tables_post.log_pw _ hv0 (u16_lt _), hv]

theorem exp_inverts_log_true (input : formal.claims.inputs.ExpInvertsLog) :
    formal.claims.exp_inverts_log input = RustM.ok true := by
  obtain ⟨a⟩ := input
  apply ok_true
  unfold formal.claims.exp_inverts_log
  simp only []
  simp only [engine.field.GF_MODULUS]
  step*
  · have ha : a = 0#u16 := by assumption
    simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    rw [log_a_post, get_eq, i_post, ha]
    simpa using tables_post.log_zero
  · have ha : ¬ a = 0#u16 := by assumption
    have ha0 : a.val ≠ 0 := fun h => ha (UScalar.eq_of_val_eq (by simpa using h))
    have hl : log_a.val = get tables.log a.val := by
      rw [log_a_post, get_eq, i_post]; simp
    simp only [decide_eq_true_eq]
    apply UScalar.eq_of_val_eq
    apply toPoly_inj _ _ (u16_lt _) (u16_lt _)
    have hi1 : i1.val = log_a.val := by rw [i1_post]; simp
    rw [i2_post, get_eq, hi1, tables_post.exp_pw _ (u16_lt _), hl,
      tables_post.log_pw _ ha0 (u16_lt _)]
  · have ha : ¬ a = 0#u16 := by assumption
    have ha0 : a.val ≠ 0 := fun h => ha (UScalar.eq_of_val_eq (by simpa using h))
    have hl : log_a.val = get tables.log a.val := by
      rw [log_a_post, get_eq, i_post]; simp
    have := tables_post.log_lt _ ha0 (u16_lt a)
    scalar_tac

theorem mul_is_polynomial_mul_true (input : formal.claims.inputs.MulIsPolynomialMul) :
    formal.claims.mul_is_polynomial_mul input = RustM.ok true := by
  obtain ⟨a, log_m⟩ := input
  apply ok_true
  unfold formal.claims.mul_is_polynomial_mul
  simp only []
  step*
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  have hi : i.val = log_m.val := by rw [i_post]; simp
  rw [i1_post, product_post, toPoly_fmul, i4_post, i2_post, i3_post, m_post, get_eq, hi,
    tables_post.exp_pw _ (u16_lt _), pmul_pw _ _ (toPoly_lt _)]

theorem nonzero_has_inverse_true (input : formal.claims.inputs.NonzeroHasInverse) :
    formal.claims.nonzero_has_inverse input = RustM.ok true := by
  obtain ⟨a⟩ := input
  apply ok_true
  unfold formal.claims.nonzero_has_inverse
  simp only []
  simp only [engine.field.GF_MODULUS]
  step*
  have ha : ¬ a = 0#u16 := by assumption
  have ha0 : a.val ≠ 0 := fun h => ha (UScalar.eq_of_val_eq (by simpa using h))
  have hl : i1.val = get tables.log a.val := by
    rw [i1_post, get_eq, i_post]; simp
  have hlt := tables_post.log_lt _ ha0 (u16_lt a)
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  apply toPoly_inj _ _ (u16_lt _) (u16_lt _)
  rw [i2_post, toPoly_fmul, ← tables_post.log_pw _ ha0 (u16_lt a), pw,
    ← Function.iterate_add_apply, log_inverse_post, hl, i3_post, get_eq,
    tables_post.exp_pw 0 (by decide)]
  have : 65535 - get tables.log a.val + get tables.log a.val = 65535 := by omega
  rw [this]
  exact pw_modulus

theorem mul_distributes_over_xor_true (input : formal.claims.inputs.MulDistributesOverXor) :
    formal.claims.mul_distributes_over_xor input = RustM.ok true := by
  obtain ⟨a, b, log_m⟩ := input
  apply ok_true
  unfold formal.claims.mul_distributes_over_xor
  simp only []
  step*
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  rw [sum_post, i_post, UScalar.val_xor, fmul_xor, i3_post, UScalar.val_xor, i1_post, i2_post]

@[step] theorem sub_mod.spec (x y : Std.U16) :
    engine.field.sub_mod x y ⦃ r => (r.val + y.val) % 65535 = x.val % 65535 ⦄ := by
  unfold engine.field.sub_mod
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step*
  have hx := u16_lt x
  have hy := u16_lt y
  have hsz : UScalar.size UScalarTy.U32 = 4294967296 := by
    simp; scalar_tac
  have hd : dif.val = (x.val + (4294967296 - y.val)) % 4294967296 := by
    rw [dif_post, core.num.U32.wrapping_sub_val_eq, i_post, i1_post, U16.cast_U32_val_eq,
      U16.cast_U32_val_eq, hsz]
  have h2 : i2.val = dif.val / 65536 := by
    rw [i2_post, Nat.shiftRight_eq_div_pow]
  have h3 : i3.val = (dif.val + i2.val) % 4294967296 := by
    rw [i3_post, core.num.U32.wrapping_add_val_eq, hsz]
  rw [UScalar.cast_val_eq, h3, h2]
  change (_ % 2 ^ 16 + _) % 65535 = _
  simp only [Nat.reducePow]
  by_cases h : y.val ≤ x.val
  · have e : dif.val = x.val - y.val := by omega
    rw [e]
    have : (x.val - y.val) / 65536 = 0 := by omega
    rw [this]; omega
  · have e : dif.val = 4294967296 - (y.val - x.val) := by omega
    rw [e]
    have : (4294967296 - (y.val - x.val)) / 65536 = 65535 := by omega
    rw [this]; omega

theorem mul_adds_logarithms_true (input : formal.claims.inputs.MulAddsLogarithms) :
    formal.claims.mul_adds_logarithms input = RustM.ok true := by
  obtain ⟨a, log_m, log_n⟩ := input
  apply ok_true
  unfold formal.claims.mul_adds_logarithms
  simp only []
  simp only [engine.field.GF_MODULUS]
  step*
  have hm : modulus.val = 65535 := by rw [modulus_post]; rfl
  have h26 : i2 = i6 := by
    apply UScalar.eq_of_val_eq
    rw [i2_post, i6_post, i5_post, hm, sum_post, i3_post, i4_post]
    simp only [U16.cast_U32_val_eq]
    exact i_post
  simp only [h26, ↓reduceIte]
  have hl1 := u16_lt i1
  have hl2 := u16_lt log_n
  step as ⟨i7, i7_post⟩
  have h7 : i7.val = log_n.val := by rw [i7_post]; simp
  have hd : difference.val = i1.val := by rw [difference_post]; simp
  step as ⟨i8, i8_post⟩
  step as ⟨i9, i9_post⟩
  step as ⟨i10, i10_post⟩
  step as ⟨i11, i11_post⟩
  have h911 : i9 = i11 := by
    apply UScalar.eq_of_val_eq
    rw [i9_post, i11_post, i8_post, hm, hd, h7, i10_post]
    simp only [U16.cast_U32_val_eq]
    exact i1_post
  simp only [h911, decide_true, ↓reduceIte]
  step*
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  apply toPoly_inj _ _ (u16_lt _) (u16_lt _)
  rw [twice_post, toPoly_fmul, i7_post, toPoly_fmul, i8_post, toPoly_fmul,
    ← Function.iterate_add_apply]
  apply tx_iter_congr _ _ _ (toPoly_lt _)
  rw [i_post, Nat.add_comm]

end
end commonware_verification_reed_solomon.field
