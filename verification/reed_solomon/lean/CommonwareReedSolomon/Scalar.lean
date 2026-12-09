module
public import CommonwareReedSolomon.Field

/-! # The `Scalar` engine's lookups

Proves `mul16_is_mul` of `cryptography/src/reed_solomon/formal/claims.rs`. Checked; nothing here
is trusted. -/

namespace commonware_verification_reed_solomon.scalar
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
@[expose] public section

/-- The lookups of one multiplier. -/
abbrev Lut := Array (Array Std.U16 16#usize) 4#usize

/-- Entry `[r][k]` of the lookups, as a number. -/
def ent (lut : Lut) (r k : Nat) : Nat := ((lut.val[r]!).val[k]!).val

/-- Bits that do not overlap add. -/
theorem xor_disjoint (u v k : Nat) (hu : u < 2 ^ k) : u ^^^ (2 ^ k * v) = 2 ^ k * v + u := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul_add _ hu]
  by_cases h : j < k
  · have : ¬ j ≥ k := by omega
    simp [h, this]
  · have hj : u < 2 ^ j := Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
    have : j ≥ k := by omega
    simp [h, this, Nat.testBit_lt_two_pow hj]

theorem ent_set (lut : Lut) (r : Std.Usize) (row : Array Std.U16 16#usize) (r' k : Nat)
    (hr : r.val < 4) :
    ent (lut.set r row) r' k = if r' = r.val then (row.val[k]!).val else ent lut r' k := by
  unfold ent
  have hlen : lut.val.length = 4 := by simp
  by_cases h : r' = r.val
  · subst h; simp [hr, hlen]
  · simp [h]

theorem ent_set_ne (lut : Lut) (r : Std.Usize) (row : Array Std.U16 16#usize) (r' k : Nat)
    (hr : r.val < 4) (h : r' ≠ r.val) : ent (lut.set r row) r' k = ent lut r' k := by
  simp only [ent_set _ _ _ _ _ hr, h, ite_false]

theorem ent_set_eq (lut : Lut) (r : Std.Usize) (row : Array Std.U16 16#usize) (n k : Nat)
    (hn : r.val = n) (hr : n < 4) : ent (lut.set r row) n k = (row.val[k]!).val := by
  simp only [ent_set _ _ _ _ _ (show r.val < 4 by omega), hn, ite_true]

theorem row_set (row : Array Std.U16 16#usize) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (hi : i.val < 16) :
    ((row.set i x).val[k]!).val = if k = i.val then x.val else (row.val[k]!).val := by
  have hlen : row.val.length = 16 := by simp
  by_cases h : k = i.val
  · subst h; simp [hi, hlen]
  · simp [h]

theorem row_eq (lut : Lut) (r k : Nat) (h : r < lut.val.length) :
    ((lut.val[r]'h).val[k]!).val = ent lut r k := by
  simp [ent, List.getElem?_eq_getElem h]

theorem ent_eq (lut : Lut) (r j : Nat) (hr : r < lut.val.length)
    (hj : j < (lut.val[r]'hr).val.length) : ((lut.val[r]'hr).val[j]'hj).val = ent lut r j := by
  simp [ent, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hj]

/-- What `fill_mul16_entry` writes for the multiplier with logarithm `n`. -/
def LutSpec (lut : Lut) (n : Nat) : Prop :=
  ∀ k < 16, ent lut 0 k = fmul k n ∧ ent lut 1 k = fmul (16 * k) n ∧
    ent lut 2 k = fmul (256 * k) n ∧ ent lut 3 k = fmul (4096 * k) n

theorem fill_mul16_entry_loop.spec (lut : Lut) (log_m : Std.U16) (exp log : Table)
    (i : Std.Usize) (h : TableSpec exp log) (hi : i.val ≤ 16)
    (hinv : ∀ k < i.val, ent lut 0 k = fmul k log_m.val ∧ ent lut 1 k = fmul (16 * k) log_m.val ∧
      ent lut 2 k = fmul (256 * k) log_m.val ∧ ent lut 3 k = fmul (4096 * k) log_m.val) :
    engine.field.fill_mul16_entry_loop lut log_m exp log i ⦃ r => LutSpec r log_m.val ⦄ := by
  unfold engine.field.fill_mul16_entry_loop
  have hnb := numBits_ge
  have hsz := usize_size_ge
  step*
  · have hlt : i.val < 16 := by scalar_tac
    have v1 : i1.val = i.val := by
      rw [i1_post, UScalar.cast_val_eq]
      change _ % 2 ^ 16 = _
      omega
    have v4 : i4.val = 16 * i.val := by
      have hs : i3.val = 16 * i.val := by
        rw [i3_post, Nat.shiftLeft_eq]
        simp only [Nat.reducePow]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [i4_post, UScalar.cast_val_eq, hs]
      change _ % 2 ^ 16 = _
      omega
    have v7 : i7.val = 256 * i.val := by
      have hs : i6.val = 256 * i.val := by
        rw [i6_post, Nat.shiftLeft_eq]
        simp only [Nat.reducePow]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [i7_post, UScalar.cast_val_eq, hs]
      change _ % 2 ^ 16 = _
      omega
    have v10 : i10.val = 4096 * i.val := by
      have hs : i9.val = 4096 * i.val := by
        rw [i9_post, Nat.shiftLeft_eq]
        simp only [Nat.reducePow]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [i10_post, UScalar.cast_val_eq, hs]
      change _ % 2 ^ 16 = _
      omega
    have e0 : ∀ k, ent (index_mut_back3 a7) 0 k = if k = i.val then i2.val else ent lut 0 k := by
      intro k
      rw [index_mut_back3_post, ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back2_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back1_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back_post,
        ent_set_eq _ _ _ 0 _ (by simp) (by simp), a1_post, row_set _ _ _ _ hlt, a_post, row_eq]
    have e1 : ∀ k, ent (index_mut_back3 a7) 1 k = if k = i.val then i5.val else ent lut 1 k := by
      intro k
      rw [index_mut_back3_post, ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back2_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back1_post,
        ent_set_eq _ _ _ 1 _ (by simp) (by simp), a3_post, row_set _ _ _ _ hlt, a2_post, row_eq,
        index_mut_back_post, ent_set_ne _ _ _ _ _ (by simp) (by simp)]
    have e2 : ∀ k, ent (index_mut_back3 a7) 2 k = if k = i.val then i8.val else ent lut 2 k := by
      intro k
      rw [index_mut_back3_post, ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back2_post,
        ent_set_eq _ _ _ 2 _ (by simp) (by simp), a5_post, row_set _ _ _ _ hlt, a4_post, row_eq,
        index_mut_back1_post, ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp)]
    have e3 : ∀ k, ent (index_mut_back3 a7) 3 k = if k = i.val then i11.val else ent lut 3 k := by
      intro k
      rw [index_mut_back3_post, ent_set_eq _ _ _ 3 _ (by simp) (by simp), a7_post,
        row_set _ _ _ _ hlt, a6_post, row_eq, index_mut_back2_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back1_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp), index_mut_back_post,
        ent_set_ne _ _ _ _ _ (by simp) (by simp)]
    intro k hk
    rw [e0, e1, e2, e3]
    by_cases hki : k = i.val
    · subst hki
      simp only [ite_true]
      rw [i2_post, v1, i5_post, v4, i8_post, v7, i11_post, v10]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [hki, ite_false]
      exact hinv k (by scalar_tac)
  · have : i.val = 16 := by scalar_tac
    rw [this] at hinv
    exact hinv
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem mul16_entry.spec (log_m : Std.U16) (t : formal.environment.harness.Tables)
    (h : TableSpec t.exp t.log) :
    formal.environment.harness.mul16_entry log_m t ⦃ r => LutSpec r log_m.val ⦄ := by
  unfold formal.environment.harness.mul16_entry engine.field.fill_mul16_entry
  exact fill_mul16_entry_loop.spec _ log_m t.exp t.log 0#usize h (by simp) (by simp)

@[step] theorem mul16.spec (lut : Lut) (lo hi : Std.U8) (n : Nat) (h : LutSpec lut n) :
    engine.field.mul16 lut lo hi ⦃ r => r.val = fmul (lo.val + 256 * hi.val) n ⦄ := by
  unfold engine.field.mul16
  step*
  have hlo : lo.val < 256 := by scalar_tac
  have hhi : hi.val < 256 := by scalar_tac
  have n0 : i1.val = lo.val % 16 := by
    rw [i1_post, U8.cast_Usize_val_eq, i_post, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have n1 : i4.val = lo.val / 16 := by
    rw [i4_post, U8.cast_Usize_val_eq, i3_post, Nat.shiftRight_eq_div_pow]
  have n2 : i8.val = hi.val % 16 := by
    rw [i8_post, U8.cast_Usize_val_eq, i7_post, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have n3 : i12.val = hi.val / 16 := by
    rw [i12_post, U8.cast_Usize_val_eq, i11_post, Nat.shiftRight_eq_div_pow]
  have v0 : i2.val = fmul (lo.val % 16) n := by
    subst i2_post a_post
    rw [ent_eq, n0]; exact (h _ (by omega)).1
  have v1 : i5.val = fmul (16 * (lo.val / 16)) n := by
    subst i5_post a1_post
    rw [ent_eq, n1]; exact (h _ (by omega)).2.1
  have v2 : i9.val = fmul (256 * (hi.val % 16)) n := by
    subst i9_post a2_post
    rw [ent_eq, n2]; exact (h _ (by omega)).2.2.1
  have v3 : i13.val = fmul (4096 * (hi.val / 16)) n := by
    subst i13_post a3_post
    rw [ent_eq, n3]; exact (h _ (by omega)).2.2.2
  rw [UScalar.val_xor, i10_post, UScalar.val_xor, i6_post, UScalar.val_xor, v0, v1, v2, v3,
    ← fmul_xor, ← fmul_xor, ← fmul_xor]
  congr 1
  have h1 : lo.val % 16 ^^^ 16 * (lo.val / 16) = lo.val := by
    have := xor_disjoint (lo.val % 16) (lo.val / 16) 4 (by omega)
    simp only [Nat.reducePow] at this
    omega
  have h2 : lo.val ^^^ 256 * (hi.val % 16) = 256 * (hi.val % 16) + lo.val := by
    have := xor_disjoint lo.val (hi.val % 16) 8 (by omega)
    simpa only [Nat.reducePow] using this
  have h3 : (256 * (hi.val % 16) + lo.val) ^^^ 4096 * (hi.val / 16) =
      4096 * (hi.val / 16) + (256 * (hi.val % 16) + lo.val) := by
    have := xor_disjoint (256 * (hi.val % 16) + lo.val) (hi.val / 16) 12 (by omega)
    simpa only [Nat.reducePow] using this
  rw [h1, h2, h3]
  omega

theorem mul16_is_mul_true (input : formal.claims.inputs.Mul16IsMul) :
    formal.claims.mul16_is_mul input = RustM.ok true := by
  obtain ⟨a, log_m⟩ := input
  apply ok_true
  unfold formal.claims.mul16_is_mul
  simp only []
  step*

end
end commonware_verification_reed_solomon.scalar
