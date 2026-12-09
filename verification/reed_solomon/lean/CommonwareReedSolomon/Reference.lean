module
public import CommonwareReedSolomon.Gen.Funs
public import CommonwareReedSolomon.Bits
public import CommonwareVerification.Result
public import CommonwareReedSolomon.Clone

/-! # The reference definitions

What the Rust functions of `formal/environment/model/reference.rs` compute, in terms of `Bits.lean`. Checked;
nothing here is trusted. -/

namespace commonware_verification_reed_solomon.reference
open Aeneas Aeneas.Std
open commonware_verification_reed_solomon.bits
@[expose] public section

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

theorem usize_size_ge : 4294967296 ≤ Usize.size := by
  have := Usize.size_def
  scalar_tac

theorem usize_pow_ge : 4294967296 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-- The state update of the shift register, on `usize`. -/
theorem shift_val (i shifted : Std.Usize) (hi : i.val < 65536)
    (h : shifted.val = i.val <<< 1 % Usize.size) : shifted.val = 2 * i.val := by
  have := usize_size_ge
  rw [h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

@[step] theorem times_x.spec (a : Std.U16) :
    formal.environment.model.reference.times_x a ⦃ r => r.val = tx a.val ⦄ := by
  unfold formal.environment.model.reference.times_x
  have ha : a.val < 65536 := by scalar_tac
  have hsz := usize_pow_ge
  have hnb := numBits_ge
  step*
  · have hi : i.val = a.val := by
      rw [i_post]; simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hs := shift_val i shifted (by omega) shifted_post
    have hge : 65536 ≤ 2 * a.val := by
      have : engine.field.GF_ORDER.val ≤ shifted.val := by scalar_tac
      simp [engine.field.GF_ORDER] at this
      omega
    have h1 : i1.val = tx a.val := by
      rw [i1_post, UScalar.val_xor, hs, hi, tx_rust _ ha]
      simp [hge, engine.field.GF_POLYNOMIAL]
    rw [UScalar.cast_val_eq, h1]
    exact Nat.mod_eq_of_lt (tx_lt _)
  · have hi : i.val = a.val := by
      rw [i_post]; simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hs := shift_val i shifted (by omega) shifted_post
    have hlt : ¬ 65536 ≤ 2 * a.val := by
      have : ¬ engine.field.GF_ORDER.val ≤ shifted.val := by scalar_tac
      simp [engine.field.GF_ORDER] at this
      omega
    have h1 : shifted.val = tx a.val := by
      rw [hs, hi, tx_rust _ ha]
      simp [hlt]
    rw [UScalar.cast_val_eq, h1]
    exact Nat.mod_eq_of_lt (tx_lt _)

/-- `(b >> i) & 1 == 1` tests bit `i`. -/
theorem bit_test (b i1 i2 : Std.U16) (i : Nat) (h1 : i1.val = b.val >>> i)
    (h2 : i2.val = (i1 &&& 1#u16).val) : (i2 = 1#u16) ↔ b.val.testBit i = true := by
  have : i2.val = b.val >>> i % 2 := by
    rw [h2, UScalar.val_and, h1]; simp [Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow] at *
  constructor
  · intro h; rw [h] at this; simp at this; simp; omega
  · intro h; simp at h; apply UScalar.eq_of_val_eq; simp; omega

theorem polynomial_mul_loop.spec (b product shifted : Std.U16) (i : Std.Usize) (a : Nat)
    (hi : i.val ≤ 16) (hs : shifted.val = tx^[i.val] a)
    (hp : product.val = xsum (fun k => tx^[k] a) b.val i.val) :
    formal.environment.model.reference.polynomial_mul_loop b product shifted i ⦃ r => r.val = pmul a b.val ⦄ := by
  unfold formal.environment.model.reference.polynomial_mul_loop
  simp only [engine.field.GF_BITS]
  step*
  · have hbit := bit_test b i1 i2 i.val i1_post i2_post
    have hlt : i.val < 16 := by scalar_tac
    split
    · rename_i h
      step as ⟨shifted1, hs1⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = i.val + 1 := by scalar_tac
      exact polynomial_mul_loop.spec b _ shifted1 i3 a (by scalar_tac)
        (by rw [hs1, hs, hi3', Function.iterate_succ_apply'])
        (by rw [hi3', xsum, hbit.1 h, UScalar.val_xor, hp, hs]; rfl)
    · rename_i h
      step as ⟨shifted1, hs1⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = i.val + 1 := by scalar_tac
      have : b.val.testBit i.val = false := by
        cases hb : b.val.testBit i.val
        · rfl
        · exact absurd (hbit.2 hb) h
      exact polynomial_mul_loop.spec b _ shifted1 i3 a (by scalar_tac)
        (by rw [hs1, hs, hi3', Function.iterate_succ_apply'])
        (by rw [hi3', xsum, this, hp]; simp)
  · have : i.val = 16 := by scalar_tac
    rw [hp, this]; rfl
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem polynomial_mul.spec (a b : Std.U16) :
    formal.environment.model.reference.polynomial_mul a b ⦃ r => r.val = pmul a.val b.val ⦄ := by
  unfold formal.environment.model.reference.polynomial_mul
  exact polynomial_mul_loop.spec b 0#u16 a 0#usize a.val (by simp) (by simp) (by simp [xsum])

theorem cantor_basis_val : engine.field.CANTOR_BASIS.val.map (fun x => x.val) = cantor := by
  unfold engine.field.CANTOR_BASIS
  rfl

theorem cantor_basis_get (k : Nat) (hk : k < 16) :
    (engine.field.CANTOR_BASIS.val[k]!).val = cantor[k]! := by
  rw [← cantor_basis_val]
  have hlen : engine.field.CANTOR_BASIS.val.length = 16 := by simp
  simp [hk, hlen]

theorem cantor_to_polynomial_loop.spec (value polynomial : Std.U16) (i : Std.Usize)
    (hi : i.val ≤ 16) (hp : polynomial.val = xsum (fun k => cantor[k]!) value.val i.val) :
    formal.environment.model.reference.cantor_to_polynomial_loop value polynomial i ⦃ r =>
      r.val = toPoly value.val ⦄ := by
  unfold formal.environment.model.reference.cantor_to_polynomial_loop
  simp only [engine.field.GF_BITS]
  step*
  · have hbit := bit_test value i1 i2 i.val i1_post i2_post
    have hlt : i.val < 16 := by scalar_tac
    split
    · rename_i h
      step as ⟨c, hc⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = i.val + 1 := by scalar_tac
      have hcv : c.val = cantor[i.val]! := by
        rw [hc, ← cantor_basis_get i.val hlt]
        simp [hlt]
      exact cantor_to_polynomial_loop.spec value _ i3 (by scalar_tac)
        (by rw [hi3', xsum, hbit.1 h, UScalar.val_xor, hp, hcv]; rfl)
    · rename_i h
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = i.val + 1 := by scalar_tac
      have : value.val.testBit i.val = false := by
        cases hb : value.val.testBit i.val
        · rfl
        · exact absurd (hbit.2 hb) h
      exact cantor_to_polynomial_loop.spec value _ i3 (by scalar_tac)
        (by rw [hi3', xsum, this, hp]; simp)
  · have : i.val = 16 := by scalar_tac
    rw [hp, this]; rfl
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem cantor_to_polynomial.spec (a : Std.U16) :
    formal.environment.model.reference.cantor_to_polynomial a ⦃ r => r.val = toPoly a.val ⦄ := by
  unfold formal.environment.model.reference.cantor_to_polynomial
  exact cantor_to_polynomial_loop.spec a 0#u16 0#usize (by simp) (by simp [xsum])

end
end commonware_verification_reed_solomon.reference
