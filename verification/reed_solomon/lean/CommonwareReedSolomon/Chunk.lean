module
public import CommonwareReedSolomon.Scalar

/-! # Chunks

Proves `chunk_mul_is_elementwise` and `chunk_mul_add_is_elementwise` of
`cryptography/src/reed_solomon/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.chunk
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.scalar
@[expose] public section

/-- A chunk of 32 elements. -/
abbrev Chunk := Array Std.U8 64#usize

/-- Byte `k` of a chunk, as a number. -/
def byte (c : Chunk) (k : Nat) : Nat := (c.val[k]!).val

/-- Element `k` of a chunk: low byte `k`, high byte `k + 32`. -/
def elem (c : Chunk) (k : Nat) : Nat := byte c k + 256 * byte c (k + 32)

theorem byte_lt (c : Chunk) (k : Nat) : byte c k < 256 := by
  unfold byte; scalar_tac

theorem byte_eq (c : Chunk) (k : Nat) (h : k < c.val.length) : (c.val[k]'h).val = byte c k := by
  simp [byte, List.getElem?_eq_getElem h]

theorem byte_set (c : Chunk) (i : Std.Usize) (x : Std.U8) (k : Nat) (hi : i.val < 64) :
    byte (c.set i x) k = if k = i.val then x.val else byte c k := by
  unfold byte
  have hlen : c.val.length = 64 := by simp
  by_cases h : k = i.val
  · subst h; simp [hi, hlen]
  · simp [h]

/-- A low byte and a high byte make an element. -/
theorem or_bytes (lo hi : Nat) (hlo : lo < 256) : lo ||| hi <<< 8 = lo + 256 * hi := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 8) hlo hi
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm hi, ← this]
  simp only [Nat.reducePow]
  omega

@[step] theorem element.spec (chunk : Chunk) (i : Std.Usize) (hi : i.val < 32) :
    formal.environment.model.reference.element chunk i ⦃ r => r.val = elem chunk i.val ⦄ := by
  unfold formal.environment.model.reference.element
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*
  have h2 : i2.val = byte chunk i.val := by rw [i2_post, U8.cast_U16_val_eq, i1_post, byte_eq]
  have h4 : i4.val = i.val + 32 := by scalar_tac
  have h6 : i6.val = byte chunk (i.val + 32) := by
    rw [i6_post, U8.cast_U16_val_eq, i5_post, byte_eq, h4]
  have hb := byte_lt chunk (i.val + 32)
  have h7 : i7.val = i6.val <<< 8 := by
    rw [i7_post, Nat.shiftLeft_eq, h6]
    apply Nat.mod_eq_of_lt
    have : U16.size = 65536 := by scalar_tac
    rw [this]
    simp only [Nat.reducePow]
    omega
  rw [UScalar.val_or, h7, or_bytes _ _ (by rw [h2]; exact byte_lt _ _), h2, h6]
  rfl

/-- The two bytes written for a product. -/
theorem split_bytes (prod : Std.U16) (i5 i8 : Std.U8) (i6 : Std.U16)
    (h5 : i5 = UScalar.cast UScalarTy.U8 prod) (h6 : i6.val = prod.val >>> 8)
    (h8 : i8 = UScalar.cast UScalarTy.U8 i6) :
    i5.val = prod.val % 256 ∧ i8.val = prod.val / 256 := by
  have hp := u16_lt prod
  constructor
  · rw [h5, UScalar.cast_val_eq]; rfl
  · rw [h8, UScalar.cast_val_eq, h6, Nat.shiftRight_eq_div_pow]
    change _ % 2 ^ 8 = _
    simp only [Nat.reducePow]
    omega

theorem mul16_chunk_loop.spec (lut : Lut) (x : Chunk) (i : Std.Usize) (x0 : Chunk) (n : Nat)
    (hl : LutSpec lut n) (hi : i.val ≤ 32)
    (hdone : ∀ k < i.val, elem x k = fmul (elem x0 k) n)
    (htodo : ∀ k, i.val ≤ k → k < 32 → byte x k = byte x0 k ∧ byte x (k + 32) = byte x0 (k + 32)) :
    engine.field.mul16_chunk_loop lut x i ⦃ r => ∀ k < 32, elem r k = fmul (elem x0 k) n ⦄ := by
  unfold engine.field.mul16_chunk_loop
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*
  case x0 => exact x0
  case hdone =>
    have hlt : i.val < 32 := by scalar_tac
    have h3 : i3.val = i.val + 32 := by scalar_tac
    have h7 : i7.val = i.val + 32 := by scalar_tac
    obtain ⟨b5, b8⟩ := split_bytes prod i5 i8 i6 i5_post i6_post i8_post
    have hprod : prod.val = fmul (byte x0 i.val + 256 * byte x0 (i.val + 32)) n := by
      rw [prod_post, i2_post, byte_eq, i4_post, byte_eq, h3,
        (htodo i.val (Nat.le_refl _) hlt).1, (htodo i.val (Nat.le_refl _) hlt).2]
    intro k hk
    unfold elem
    rw [a_post, x1_post, byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega),
      byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega), h7]
    by_cases hki : k = i.val
    · rw [hki]
      have e1 : ¬ i.val = i.val + 32 := by omega
      simp only [e1, ite_false, ite_true]
      rw [b5, b8, ← hprod]
      omega
    · have e1 : ¬ k = i.val + 32 := by scalar_tac
      have e2 : ¬ k + 32 = i.val := by omega
      have e3 : ¬ k + 32 = i.val + 32 := by omega
      simp only [hki, e1, e2, e3, ite_false]
      exact hdone k (by scalar_tac)
  case htodo =>
    have h7 : i7.val = i.val + 32 := by scalar_tac
    intro k hk1 hk2
    rw [a_post, x1_post, byte_set _ _ _ _ (by scalar_tac), byte_set _ _ _ _ (by scalar_tac),
      byte_set _ _ _ _ (by scalar_tac), byte_set _ _ _ _ (by scalar_tac), h7]
    have e0 : ¬ k = i.val := by scalar_tac
    have e1 : ¬ k = i.val + 32 := by omega
    have e2 : ¬ k + 32 = i.val := by omega
    have e3 : ¬ k + 32 = i.val + 32 := by omega
    simp only [e0, e1, e2, e3, ite_false]
    exact htodo k (by scalar_tac) hk2
  exact r_post _ (by assumption)
termination_by 32 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem mul16_chunk.spec (lut : Lut) (x : Chunk) (n : Nat) (hl : LutSpec lut n) :
    engine.field.mul16_chunk lut x ⦃ r => ∀ k < 32, elem r k = fmul (elem x k) n ⦄ := by
  unfold engine.field.mul16_chunk
  exact mul16_chunk_loop.spec lut x 0#usize x n hl (by simp) (by simp) (fun _ _ _ => ⟨rfl, rfl⟩)

/-- XOR of two elements, byte by byte. -/
theorem xor_bytes (a b c d : Nat) (ha : a < 256) (hc : c < 256) :
    (a ^^^ c) + 256 * (b ^^^ d) = (a + 256 * b) ^^^ (c + 256 * d) := by
  have e : ∀ u v, u < 256 → u + 256 * v = u ^^^ 2 ^ 8 * v := by
    intro u v hu
    rw [xor_disjoint u v 8 hu]
    simp only [Nat.reducePow]
    omega
  have hx : 2 ^ 8 * (b ^^^ d) = 2 ^ 8 * b ^^^ 2 ^ 8 * d := by
    have := Nat.shiftLeft_xor_distrib (a := b) (b := d) (i := 8)
    simpa [Nat.shiftLeft_eq, Nat.mul_comm] using this
  rw [e a b ha, e c d hc, e (a ^^^ c) (b ^^^ d) (Nat.xor_lt_two_pow (n := 8) ha hc), hx]
  simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm]

theorem mul16_add_chunk_loop.spec (lut : Lut) (x y : Chunk) (i : Std.Usize) (x0 : Chunk)
    (n : Nat) (hl : LutSpec lut n) (hi : i.val ≤ 32)
    (hdone : ∀ k < i.val, elem x k = elem x0 k ^^^ fmul (elem y k) n)
    (htodo : ∀ k, i.val ≤ k → k < 32 → byte x k = byte x0 k ∧ byte x (k + 32) = byte x0 (k + 32)) :
    engine.field.mul16_add_chunk_loop lut x y i ⦃ r =>
      ∀ k < 32, elem r k = elem x0 k ^^^ fmul (elem y k) n ⦄ := by
  unfold engine.field.mul16_add_chunk_loop
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*
  case x0 => exact x0
  case hdone =>
    have hlt : i.val < 32 := by scalar_tac
    have h3 : i3.val = i.val + 32 := by scalar_tac
    have h10 : i10.val = i.val + 32 := by scalar_tac
    obtain ⟨b5, b9⟩ := split_bytes prod i5 i9 i8 i5_post i8_post i9_post
    have hprod : prod.val = fmul (elem y i.val) n := by
      rw [prod_post, i2_post, byte_eq, i4_post, byte_eq, h3, elem]
    have h7 : i7.val = byte x0 i.val ^^^ prod.val % 256 := by
      rw [i7_post, UScalar.val_xor, i6_post, byte_eq, b5, (htodo i.val (Nat.le_refl _) hlt).1]
    have h12 : i12.val = byte x0 (i.val + 32) ^^^ prod.val / 256 := by
      rw [i12_post, UScalar.val_xor, i11_post, byte_eq, x1_post, byte_set _ _ _ _ (by omega), h10,
        b9]
      have e : ¬ i.val + 32 = i.val := by omega
      simp only [e, ite_false]
      rw [(htodo i.val (Nat.le_refl _) hlt).2]
    intro k hk
    by_cases hki : k = i.val
    · rw [hki, ← hprod]
      unfold elem
      rw [a_post, x1_post, byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega),
        byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega), h10]
      have e1 : ¬ i.val = i.val + 32 := by omega
      simp only [e1, ite_false, ite_true]
      rw [h7, h12, xor_bytes _ _ _ _ (byte_lt _ _) (Nat.mod_lt _ (by decide))]
      congr 1
      omega
    · rw [← hdone k (by scalar_tac)]
      unfold elem
      rw [a_post, x1_post, byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega),
        byte_set _ _ _ _ (by omega), byte_set _ _ _ _ (by omega), h10]
      have e1 : ¬ k = i.val + 32 := by scalar_tac
      have e2 : ¬ k + 32 = i.val := by omega
      have e3 : ¬ k + 32 = i.val + 32 := by omega
      simp only [hki, e1, e2, e3, ite_false]
  case htodo =>
    have h10 : i10.val = i.val + 32 := by scalar_tac
    intro k hk1 hk2
    rw [a_post, x1_post, byte_set _ _ _ _ (by scalar_tac), byte_set _ _ _ _ (by scalar_tac),
      byte_set _ _ _ _ (by scalar_tac), byte_set _ _ _ _ (by scalar_tac), h10]
    have e0 : ¬ k = i.val := by scalar_tac
    have e1 : ¬ k = i.val + 32 := by omega
    have e2 : ¬ k + 32 = i.val := by omega
    have e3 : ¬ k + 32 = i.val + 32 := by omega
    simp only [e0, e1, e2, e3, ite_false]
    exact htodo k (by scalar_tac) hk2
  exact r_post _ (by assumption)
termination_by 32 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem mul16_add_chunk.spec (lut : Lut) (x y : Chunk) (n : Nat) (hl : LutSpec lut n) :
    engine.field.mul16_add_chunk lut x y ⦃ r =>
      ∀ k < 32, elem r k = elem x k ^^^ fmul (elem y k) n ⦄ := by
  unfold engine.field.mul16_add_chunk
  exact mul16_add_chunk_loop.spec lut x y 0#usize x n hl (by simp) (by simp)
    (fun _ _ _ => ⟨rfl, rfl⟩)

theorem chunk_mul_is_elementwise_true (input : formal.claims.inputs.ChunkMulIsElementwise) :
    formal.claims.chunk_mul_is_elementwise input = RustM.ok true := by
  obtain ⟨chunk, log_m, i⟩ := input
  apply ok_true
  unfold formal.claims.chunk_mul_is_elementwise
  simp only []
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*

theorem chunk_mul_add_is_elementwise_true (input : formal.claims.inputs.ChunkMulAddIsElementwise) :
    formal.claims.chunk_mul_add_is_elementwise input = RustM.ok true := by
  obtain ⟨x, y, log_m, i⟩ := input
  apply ok_true
  unfold formal.claims.chunk_mul_add_is_elementwise
  simp only []
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*

end
end commonware_verification_reed_solomon.chunk
