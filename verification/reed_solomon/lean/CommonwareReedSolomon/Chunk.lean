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

/-- A low byte and a high byte make an element. -/
theorem or_bytes (lo hi : Nat) (hlo : lo < 256) : lo ||| hi <<< 8 = lo + 256 * hi := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 8) hlo hi
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm hi, ← this]
  simp only [Nat.reducePow]
  omega

@[step] theorem element.spec (chunk : Chunk) (i : Std.Usize) (hi : i.val < 32) :
    formal.model.reference.element chunk i ⦃ r => r.val = elem chunk i.val ⦄ := by
  unfold formal.model.reference.element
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

/-- Byte `k` of a slice, as a number. -/
def sb (s : Slice Std.U8) (k : Nat) : Nat := (s.val[k]!).val

theorem sb_lt (s : Slice Std.U8) (k : Nat) : sb s k < 256 := by
  unfold sb; scalar_tac

theorem sb_eq (s : Slice Std.U8) (k : Nat) (h : k < s.val.length) : (s.val[k]'h).val = sb s k := by
  simp [sb, List.getElem?_eq_getElem h]

theorem sb_set (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (k : Nat)
    (hi : i.val < s.val.length) : sb (s.set i x) k = if k = i.val then x.val else sb s k := by
  unfold sb
  by_cases h : k = i.val
  · subst h; simp [hi]
  · simp [h]

theorem sb_length_set (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) :
    (s.set i x).val.length = s.val.length := by simp

/-- The first half of a chunk holds the low bytes of its elements. -/
theorem sb_take (c : Chunk) (s : Slice Std.U8) (h : s.val = c.val.take 32) (k : Nat) (hk : k < 32) :
    sb s k = byte c k := by
  unfold sb byte
  rw [h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take]
  simp [hk]

/-- The second half of a chunk holds the high bytes of its elements. -/
theorem sb_drop (c : Chunk) (s : Slice Std.U8) (h : s.val = c.val.drop 32) (k : Nat) :
    sb s k = byte c (k + 32) := by
  unfold sb byte
  rw [h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
    Nat.add_comm]

/-- A chunk rebuilt from a slice of 64 bytes. -/
theorem byte_from_slice (c : Chunk) (t : Slice Std.U8) (h : t.val.length = 64) (k : Nat) :
    byte (Array.from_slice c t) k = sb t k := by
  unfold byte sb
  rw [Array.from_slice_val _ _ (by simpa using h)]

theorem sb_append_lo (t lo hi : Slice Std.U8) (h : t.val = lo.val ++ hi.val)
    (hlo : lo.val.length = 32) (k : Nat) (hk : k < 32) : sb t k = sb lo k := by
  unfold sb
  rw [h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]

theorem sb_append_hi (t lo hi : Slice Std.U8) (h : t.val = lo.val ++ hi.val)
    (hlo : lo.val.length = 32) (k : Nat) : sb t (k + 32) = sb hi k := by
  unfold sb
  rw [h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hlo, Nat.add_sub_cancel]

theorem mul16_chunk_loop.spec (lut : Lut) (n : Nat) (hl : LutSpec lut n)
    (iter : core.ops.range.Range Std.Usize) (lo hi lo0 hi0 : Slice Std.U8)
    (he : iter.end.val = 32) (hs : iter.start.val ≤ 32)
    (hlo : lo.val.length = 32) (hhi : hi.val.length = 32)
    (hdone : ∀ k < iter.start.val, sb lo k + 256 * sb hi k = fmul (sb lo0 k + 256 * sb hi0 k) n)
    (htodo : ∀ k, iter.start.val ≤ k → k < 32 → sb lo k = sb lo0 k ∧ sb hi k = sb hi0 k) :
    engine.field.mul16_chunk_loop iter lut lo hi ⦃ r =>
      r.1.val.length = 32 ∧ r.2.val.length = 32 ∧
      ∀ k < 32, sb r.1 k + 256 * sb r.2 k = fmul (sb lo0 k + 256 * sb hi0 k) n ⦄ := by
  unfold engine.field.mul16_chunk_loop
  by_cases hlt : iter.start.val < iter.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt
      as ⟨o, iter1, ho, hs1, he1⟩
    subst ho
    simp only []
    have hi : iter.start.val < 32 := by omega
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    step with scalar.mul16.spec lut b1 b2 n hl as ⟨prod, hprod⟩
    step as ⟨b3, hb3⟩
    step as ⟨s, hs'⟩
    step as ⟨b4, hb4⟩
    step as ⟨b5, hb5⟩
    step as ⟨s1, hs1'⟩
    obtain ⟨c3, c5⟩ := split_bytes prod b3 b5 b4 hb3 hb4 hb5
    have hp : prod.val = fmul (sb lo0 iter.start.val + 256 * sb hi0 iter.start.val) n := by
      rw [hprod, hb1, sb_eq, hb2, sb_eq, (htodo _ (Nat.le_refl _) hi).1,
        (htodo _ (Nat.le_refl _) hi).2]
    refine mul16_chunk_loop.spec lut n hl iter1 s s1 lo0 hi0 (by rw [he1, he]) (by omega)
      (by rw [hs', sb_length_set, hlo]) (by rw [hs1', sb_length_set, hhi]) ?_ ?_
    · intro k hk
      rw [hs1', hs', sb_set _ _ _ _ (by omega), sb_set _ _ _ _ (by omega)]
      by_cases hki : k = iter.start.val
      · simp only [hki, ite_true]
        rw [c3, c5, ← hp]
        omega
      · simp only [hki, ite_false]
        exact hdone k (by omega)
    · intro k hk1 hk2
      have hki : ¬ k = iter.start.val := by omega
      rw [hs1', hs', sb_set _ _ _ _ (by omega), sb_set _ _ _ _ (by omega)]
      simp only [hki, ite_false]
      exact htodo k (by omega) hk2
  · step with core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega)
      as ⟨o, iter1, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    exact ⟨hlo, hhi, fun k hk => hdone k (by omega)⟩
termination_by iter.end.val - iter.start.val
decreasing_by scalar_decr_tac

@[step] theorem mul16_chunk.spec (lut : Lut) (x : Chunk) (n : Nat) (hl : LutSpec lut n) :
    engine.field.mul16_chunk lut x ⦃ r => ∀ k < 32, elem r k = fmul (elem x k) n ⦄ := by
  unfold engine.field.mul16_chunk
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step as ⟨s, back, hs, hback⟩
  step as ⟨i, hi⟩
  have hlen : s.val.length = 64 := by rw [hs]; simp
  have ei : i.val = 32 := by rw [hi]
  step as ⟨lo, hi', back', hl1, hl2, hv1, hv2, hb2⟩
  have hl1' : lo.val.length = 32 := by simp only [Slice.length] at hl1; omega
  have hl2' : hi'.val.length = 32 := by simp only [Slice.length] at hl2; omega
  step with mul16_chunk_loop.spec lut n hl { start := 0#usize, «end» := i } lo hi' lo hi'
    (by simp only []; omega) (by simp) hl1' hl2' (by simp) (fun _ _ _ => ⟨rfl, rfl⟩)
    as ⟨lo1, hi1, hr1, hr2, hr3⟩
  obtain ⟨hv, hvl⟩ := hb2 lo1 hi1 (by simp only [Slice.length]; omega)
    (by simp only [Slice.length]; omega)
  have hvl' : (back' (lo1, hi1)).val.length = 64 := by simp only [Slice.length] at hvl; omega
  intro k hk
  have hr := hr3 k hk
  rw [sb_take x lo (by rw [hv1, hs, ei]) k hk, sb_drop x hi' (by rw [hv2, hs, ei]) k] at hr
  unfold elem
  rw [hback, byte_from_slice _ _ hvl', byte_from_slice _ _ hvl', sb_append_lo _ _ _ hv hr1 k hk,
    sb_append_hi _ _ _ hv hr1 k, hr]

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

theorem mul16_add_chunk_loop.spec (lut : Lut) (n : Nat) (hl : LutSpec lut n)
    (iter : core.ops.range.Range Std.Usize) (lo hi lo0 hi0 ylo yhi : Slice Std.U8)
    (he : iter.end.val = 32) (hs : iter.start.val ≤ 32)
    (hlo : lo.val.length = 32) (hhi : hi.val.length = 32)
    (hylo : ylo.val.length = 32) (hyhi : yhi.val.length = 32)
    (hdone : ∀ k < iter.start.val, sb lo k + 256 * sb hi k =
      (sb lo0 k + 256 * sb hi0 k) ^^^ fmul (sb ylo k + 256 * sb yhi k) n)
    (htodo : ∀ k, iter.start.val ≤ k → k < 32 → sb lo k = sb lo0 k ∧ sb hi k = sb hi0 k) :
    engine.field.mul16_add_chunk_loop iter lut lo hi ylo yhi ⦃ r =>
      r.1.val.length = 32 ∧ r.2.val.length = 32 ∧
      ∀ k < 32, sb r.1 k + 256 * sb r.2 k =
        (sb lo0 k + 256 * sb hi0 k) ^^^ fmul (sb ylo k + 256 * sb yhi k) n ⦄ := by
  unfold engine.field.mul16_add_chunk_loop
  by_cases hlt : iter.start.val < iter.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt
      as ⟨o, iter1, ho, hs1, he1⟩
    subst ho
    simp only []
    have hi : iter.start.val < 32 := by omega
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    step with scalar.mul16.spec lut b1 b2 n hl as ⟨prod, hprod⟩
    step as ⟨b3, hb3⟩
    step as ⟨b4, hb4⟩
    step as ⟨b5, hb5⟩
    step as ⟨s, hs'⟩
    step as ⟨b6, hb6⟩
    step as ⟨b7, hb7⟩
    step as ⟨b8, hb8⟩
    step as ⟨b9, hb9⟩
    step as ⟨s1, hs1'⟩
    obtain ⟨c3, c7⟩ := split_bytes prod b3 b7 b6 hb3 hb6 hb7
    have hp : prod.val = fmul (sb ylo iter.start.val + 256 * sb yhi iter.start.val) n := by
      rw [hprod, hb1, sb_eq, hb2, sb_eq]
    have v5 : b5.val = sb lo0 iter.start.val ^^^ prod.val % 256 := by
      rw [hb5, UScalar.val_xor, hb4, sb_eq, c3, (htodo _ (Nat.le_refl _) hi).1]
    have v9 : b9.val = sb hi0 iter.start.val ^^^ prod.val / 256 := by
      rw [hb9, UScalar.val_xor, hb8, sb_eq, c7, (htodo _ (Nat.le_refl _) hi).2]
    refine mul16_add_chunk_loop.spec lut n hl iter1 s s1 lo0 hi0 ylo yhi (by rw [he1, he])
      (by omega) (by rw [hs', sb_length_set, hlo]) (by rw [hs1', sb_length_set, hhi]) hylo hyhi
      ?_ ?_
    · intro k hk
      rw [hs1', hs', sb_set _ _ _ _ (by omega), sb_set _ _ _ _ (by omega)]
      by_cases hki : k = iter.start.val
      · simp only [hki, ite_true]
        rw [v5, v9, xor_bytes _ _ _ _ (sb_lt _ _) (Nat.mod_lt _ (by decide)), ← hp]
        congr 1
        omega
      · simp only [hki, ite_false]
        exact hdone k (by omega)
    · intro k hk1 hk2
      have hki : ¬ k = iter.start.val := by omega
      rw [hs1', hs', sb_set _ _ _ _ (by omega), sb_set _ _ _ _ (by omega)]
      simp only [hki, ite_false]
      exact htodo k (by omega) hk2
  · step with core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega)
      as ⟨o, iter1, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    exact ⟨hlo, hhi, fun k hk => hdone k (by omega)⟩
termination_by iter.end.val - iter.start.val
decreasing_by scalar_decr_tac

@[step] theorem mul16_add_chunk.spec (lut : Lut) (x y : Chunk) (n : Nat) (hl : LutSpec lut n) :
    engine.field.mul16_add_chunk lut x y ⦃ r =>
      ∀ k < 32, elem r k = elem x k ^^^ fmul (elem y k) n ⦄ := by
  unfold engine.field.mul16_add_chunk
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step as ⟨s, back, hs, hback⟩
  have hlen : s.val.length = 64 := by rw [hs]; simp
  step as ⟨i, hi⟩
  have ei : i.val = 32 := by rw [hi]
  step as ⟨lo, hi', back', hl1, hl2, hv1, hv2, hb2⟩
  have hl1' : lo.val.length = 32 := by simp only [Slice.length] at hl1; omega
  have hl2' : hi'.val.length = 32 := by simp only [Slice.length] at hl2; omega
  step as ⟨ys, hys⟩
  have hysv : ys.val = y.val := by rw [hys]; simp [Array.to_slice]
  step as ⟨ylo, yhi, hyl1, hyl2, hyv1, hyv2⟩
  have hyl1' : ylo.val.length = 32 := by simp only [Slice.length] at hyl1; omega
  have hyl2' : yhi.val.length = 32 := by
    simp only [Slice.length] at hyl2; rw [hysv] at hyl2; simp at hyl2; omega
  step with mul16_add_chunk_loop.spec lut n hl { start := 0#usize, «end» := i } lo hi' lo hi'
    ylo yhi (by simp only []; omega) (by simp) hl1' hl2' hyl1' hyl2' (by simp)
    (fun _ _ _ => ⟨rfl, rfl⟩) as ⟨lo1, hi1, hr1, hr2, hr3⟩
  obtain ⟨hv, hvl⟩ := hb2 lo1 hi1 (by simp only [Slice.length]; omega)
    (by simp only [Slice.length]; omega)
  have hvl' : (back' (lo1, hi1)).val.length = 64 := by simp only [Slice.length] at hvl; omega
  intro k hk
  have hr := hr3 k hk
  rw [sb_take x lo (by rw [hv1, hs, ei]) k hk, sb_drop x hi' (by rw [hv2, hs, ei]) k,
    sb_take y ylo (by rw [hyv1, hysv, ei]) k hk, sb_drop y yhi (by rw [hyv2, hysv, ei]) k] at hr
  unfold elem
  rw [hback, byte_from_slice _ _ hvl', byte_from_slice _ _ hvl', sb_append_lo _ _ _ hv hr1 k hk,
    sb_append_hi _ _ _ hv hr1 k, hr]

theorem chunk_mul_is_elementwise_true (chunk : Chunk) (log_m : Std.U16) (i : Std.Usize) :
    formal.claims.chunk_mul_is_elementwise chunk log_m i = RustM.ok true := by
  apply ok_true
  unfold formal.claims.chunk_mul_is_elementwise
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*

theorem chunk_mul_add_is_elementwise_true (x y : Chunk) (log_m : Std.U16) (i : Std.Usize) :
    formal.claims.chunk_mul_add_is_elementwise x y log_m i = RustM.ok true := by
  apply ok_true
  unfold formal.claims.chunk_mul_add_is_elementwise
  simp only [engine.field.SHARD_CHUNK_BYTES]
  step*

end
end commonware_verification_reed_solomon.chunk
