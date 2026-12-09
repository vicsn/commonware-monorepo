module
public import CommonwareReedSolomon.Transform

/-! # The transform claims

Proves the claims `fft_evaluates_novel_basis` and `ifft_interpolates_novel_basis` of
`cryptography/src/reed_solomon/formal/claims.rs` from the specifications of `Transform.lean`.
Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.transform_claims
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
@[expose] public section
noncomputable section

/-! ## The reference definitions -/

theorem pow_two_exists (n : Nat) (h : n.isPowerOfTwo) : ∃ k, n = 2 ^ k := by
  have h' := (Nat.isPowerOfTwo'_iff n).2 h
  simp only [Nat.isPowerOfTwo', decide_eq_true_eq] at h'
  exact ⟨n.log2, h'.symm⟩

theorem transform_fits.spec (len pos size trunc delta : Std.Usize) :
    formal.environment.model.reference.transform_fits len pos size trunc delta ⦃ b => b = true →
      (∃ k, k ≤ 16 ∧ size.val = 2 ^ k) ∧ trunc.val ≤ size.val ∧
      pos.val + size.val ≤ len.val ∧ size.val ∣ delta.val ∧
      delta.val + size.val ≤ 65536 ⦄ := by
  unfold formal.environment.model.reference.transform_fits
  simp only [engine.field.GF_ORDER]
  step as ⟨b, b_post⟩
  split
  · have hpow : (size.val).isPowerOfTwo := by
      rwa [← b_post]
    obtain ⟨k, hk⟩ := pow_two_exists _ hpow
    split
    · step*
      · rw [hk]
        positivity
      · intro hrem
        have h0 : remainder.val = 0 := by
          simp only [decide_eq_true_eq] at hrem
          rw [hrem]
          rfl
        have htr : trunc.val ≤ size.val := by
          have h : decide (trunc ≤ size) = true := by assumption
          simp only [decide_eq_true_eq] at h
          scalar_tac
        refine ⟨⟨k, ?_, hk⟩, htr, by scalar_tac, ?_, by scalar_tac⟩
        · have hle : 2 ^ k ≤ 2 ^ 16 := by
            rw [← hk]
            scalar_tac
          exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp hle
        · exact Nat.dvd_of_mod_eq_zero (by rw [← remainder_post, h0])
    · step*
  · step*

/-- The product of the values at `x` of the subspace polynomials of the set bits of `j` below
`i`. -/
def pprod (j x i : Nat) : GF :=
  ∏ b ∈ (Finset.range i).filter (fun b => j.testBit b), w (x >>> b)

theorem pprod_zero (j x : Nat) : pprod j x 0 = 1 := by simp [pprod]

theorem pprod_succ (j x i : Nat) :
    pprod j x (i + 1) = pprod j x i * (if j.testBit i then w (x >>> i) else 1) := by
  unfold pprod
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rw [mul_one]

theorem pprod_sixteen (j x : Nat) : pprod j x 16 = xb j x := rfl

theorem bit_test_usize (b i1 i2 : Std.Usize) (i : Nat) (h1 : i1.val = b.val >>> i)
    (h2 : i2.val = (i1 &&& 1#usize).val) : (i2 = 1#usize) ↔ b.val.testBit i = true := by
  have : i2.val = b.val >>> i % 2 := by
    rw [h2, UScalar.val_and, h1]; simp [Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow] at *
  constructor
  · intro h; rw [h] at this; simp at this; simp; omega
  · intro h; simp at h; apply UScalar.eq_of_val_eq; simp; omega

theorem w_gmul (r a b : Std.U16) (h : r.val = gmul a.val b.val) : w r.val = w a.val * w b.val := by
  apply GF.ext
  rw [w_val _ (by scalar_tac), h, GF.val_mul, w_val _ (by scalar_tac), w_val _ (by scalar_tac)]

theorem novel_basis_term_loop.spec (j : Std.Usize) (x : Std.U16) (exp log : Table)
    (term : Std.U16) (i : Std.Usize) (c : GF) (ht : TableSpec exp log) (hi : i.val ≤ 16)
    (hinv : w term.val = c * pprod j.val x.val i.val) :
    formal.environment.model.reference.novel_basis_term_loop j x exp log term i ⦃ r =>
      w r.val = c * xb j.val x.val ⦄ := by
  unfold formal.environment.model.reference.novel_basis_term_loop
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  split
  · have hlt : i.val < 16 := by scalar_tac
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2, _⟩
    have hbit := bit_test_usize j i1 i2 i.val hi1 hi2
    split
    · have hb : j.val.testBit i.val = true := hbit.mp (by assumption)
      step as ⟨i3, hi3, _⟩
      step with product.spec term i3 exp log ht as ⟨term1, ht1⟩
      step as ⟨i4, hi4⟩
      exact novel_basis_term_loop.spec j x exp log term1 i4 c ht (by omega) (by
        rw [hi4, pprod_succ, hb, w_gmul term1 term i3 ht1, hinv, hi3]
        simp only [↓reduceIte]
        ring)
    · have hb : ¬ j.val.testBit i.val = true := fun h => by
        have hne : ¬ i2 = 1#usize := by assumption
        exact hne (hbit.mpr h)
      step as ⟨i4, hi4⟩
      exact novel_basis_term_loop.spec j x exp log term i4 c ht (by omega) (by
        rw [hi4, pprod_succ, hinv]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_one])
  · have h16 : i.val = 16 := by scalar_tac
    step*
    rw [hinv, h16, pprod_sixteen]
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

theorem novel_basis_eval_loop.spec (c : Slice Std.U16) (x : Std.U16) (exp log : Table)
    (sum : Std.U16) (j : Std.Usize) (ht : TableSpec exp log) (hj : j.val ≤ c.val.length)
    (hinv : w sum.val = novEval (gs c) j.val x.val) :
    formal.environment.model.reference.novel_basis_eval_loop c x exp log sum j ⦃ r =>
      w r.val = novEval (gs c) c.val.length x.val ⦄ := by
  unfold formal.environment.model.reference.novel_basis_eval_loop
  dsimp only
  split
  · have hlt : j.val < c.val.length := by scalar_tac
    step as ⟨i1, hi1⟩
    step with novel_basis_term_loop.spec j x exp log i1 0#usize (gs c j.val) ht (by simp)
      (by rw [hi1, gs_index c _ hlt]; simp [pprod_zero]) as ⟨i2, hi2⟩
    step as ⟨sum1, hs1, _⟩
    step as ⟨j1, hj1⟩
    exact novel_basis_eval_loop.spec c x exp log sum1 j1 ht (by omega) (by
      have e1 : sum1 = sum ^^^ i2 := UScalar.eq_of_val_eq hs1
      rw [e1, w_xor_u16, hinv, hi2, hj1]
      unfold novEval
      rw [Finset.sum_range_succ])
  · have hje : j.val = c.val.length := by scalar_tac
    step*
termination_by c.val.length - j.val
decreasing_by scalar_decr_tac

/-! ## The harness -/

theorem copy_block_loop.spec (data : Slice Std.U16) (pos size : Std.Usize)
    (block : alloc.vec.Vec Std.U16) (i : Std.Usize) (hi : i.val ≤ size.val)
    (hlen : pos.val + size.val ≤ data.val.length) (hb : block.val.length = i.val)
    (hinv : ∀ j < i.val, gv block j = gs data (pos.val + j)) :
    formal.environment.harness.copy_block_loop data pos size block i ⦃ r =>
      r.val.length = size.val ∧ ∀ j < size.val, gv r j = gs data (pos.val + j) ⦄ := by
  unfold formal.environment.harness.copy_block_loop
  split
  · have hlt : i.val < size.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec block i2 (by scalar_tac) as ⟨block1, hb1⟩
    step as ⟨i3, hi3⟩
    exact copy_block_loop.spec data pos size block1 i3 (by omega) hlen
      (by rw [hb1]; simp; omega) (by
        intro j hj
        by_cases hji : j < i.val
        · rw [← hinv j hji]
          unfold gv
          rw [hb1]
          simp [List.getElem?_append_left (show j < block.val.length by omega)]
        · have hje : j = i.val := by omega
          subst hje
          rw [← hi1, ← gs_index data _ (by omega), ← hi2]
          unfold gv
          rw [hb1]
          simp [← hb])
  · have he : i.val = size.val := by scalar_tac
    step*
termination_by size.val - i.val
decreasing_by scalar_decr_tac

theorem is_zero_loop.spec (data : Slice Std.U16) (stop : Std.Usize) (zero : Bool)
    (i : Std.Usize) (hend : stop.val ≤ data.val.length) :
    formal.environment.model.reference.is_zero_loop data stop zero i ⦃ r =>
      r = true → zero = true ∧ ∀ k, i.val ≤ k → k < stop.val → gs data k = 0 ⦄ := by
  unfold formal.environment.model.reference.is_zero_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨i1, hi1⟩
    split
    · step as ⟨i2, hi2⟩
      step with is_zero_loop.spec data stop false i2 hend as ⟨r, hr⟩
      have hrt : r = true := by assumption
      exact absurd (hr hrt).1 (by decide)
    · have h0 : i1 = 0#u16 := by
        have h : ¬ (i1 != 0#u16) = true := by assumption
        apply UScalar.eq_of_val_eq
        simpa using h
      step as ⟨i2, hi2⟩
      step with is_zero_loop.spec data stop zero i2 hend as ⟨r, hr⟩
      have hrt : r = true := by assumption
      refine ⟨(hr hrt).1, ?_⟩
      intro k hk1 hk2
      by_cases hki : k = i.val
      · rw [hki, ← gs_index data _ (by omega), ← hi1, h0]
        rfl
      · exact (hr hrt).2 k (by omega) hk2
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-! ## The claims -/

theorem deref_val (v : alloc.vec.Vec Std.U16) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem gs_deref (v : alloc.vec.Vec Std.U16) (j : Nat) : gs v.deref j = gv v j := by
  unfold gs gv
  rw [deref_val]

theorem cast_point (i1 : Std.Usize) (p : Std.U16) (n : Nat) (hn : n < 65536)
    (hi : i1.val = n) (hp : p = UScalar.cast .U16 i1) : p.val = n := by
  rw [hp, UScalar.cast_val_eq, hi]
  exact Nat.mod_eq_of_lt hn

theorem fft_evaluates_novel_basis_true (input : formal.claims.inputs.FftEvaluatesNovelBasis) :
    formal.claims.fft_evaluates_novel_basis input = RustM.ok true := by
  obtain ⟨data, pos, size, trunc, delta, t⟩ := input
  apply ok_true
  unfold formal.claims.fft_evaluates_novel_basis
  simp only [clone.bind_vec_clone_u16]
  step with transform_fits.spec as ⟨b, hb⟩
  split
  · obtain ⟨⟨k, hk, hsize⟩, htr, hlen, hdel, hbound⟩ := hb (by assumption)
    split
    · step*
    · have htt : t.val < trunc.val := by scalar_tac
      have hlen' : pos.val + size.val ≤ data.val.length := by scalar_tac
      step as ⟨tables, htab⟩
      step as ⟨skew, hsk⟩
      step with copy_block_loop.spec data.deref pos size (alloc.vec.Vec.new Std.U16) 0#usize
        (by simp) (by rw [deref_val]; exact hlen') (by simp) (by intro j hj; simp at hj)
        as ⟨coefs, hcl, hcv⟩
      step with fft.spec { data := data, exp := tables.exp, log := tables.log } skew pos size
        trunc delta k htab hsk hk hsize htr hlen' hdel hbound as ⟨e, hse, hfe, hve⟩
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨i2, hi2⟩
      have hlen2 : i2.val < e.data.val.length := by
        rw [hse.1]
        show i2.val < data.val.length
        omega
      step as ⟨i3, hi3⟩
      step with novel_basis_eval_loop.spec coefs.deref x tables.exp tables.log 0#u16 0#usize
        htab (by simp) (by simp [novEval]) as ⟨i4, hi4⟩
      simp only [decide_eq_true_eq]
      apply UScalar.eq_of_val_eq
      apply w_inj _ _ (by scalar_tac) (by scalar_tac)
      have hxv : x.val = delta.val + t.val := cast_point i1 x _ (by omega) hi1 hx
      rw [hi4, hi3, gv_index e.data _ hlen2, hi2, hxv]
      have h := hve t.val htt
      show g e (pos.val + t.val) = _
      rw [h]
      rw [deref_val, hcl]
      exact novEval_congr _ _ _ _ (fun j hj => by
        rw [gs_deref, hcv j hj, gs_deref]
        rfl)
  · step*

theorem ifft_interpolates_novel_basis_true (input : formal.claims.inputs.IfftInterpolatesNovelBasis) :
    formal.claims.ifft_interpolates_novel_basis input = RustM.ok true := by
  obtain ⟨data, pos, size, trunc, delta, t⟩ := input
  apply ok_true
  unfold formal.claims.ifft_interpolates_novel_basis
  simp only [clone.bind_vec_clone_u16]
  step with transform_fits.spec as ⟨b, hb⟩
  split
  · obtain ⟨⟨k, hk, hsize⟩, htr, hlen, hdel, hbound⟩ := hb (by assumption)
    by_cases hts : t < size
    · simp only [hts, decide_true, Std.bind_ok, ↓reduceIte]
      have htt : t.val < size.val := by scalar_tac
      have hlen' : pos.val + size.val ≤ data.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with is_zero_loop.spec data.deref i2 true i1 (by rw [deref_val]; omega) as ⟨b1, hb1⟩
      split
      · have hz := hb1 (by assumption)
        step as ⟨tables, htab⟩
        step as ⟨skew, hsk⟩
        step as ⟨i3, hi3⟩
        step as ⟨value, hvalue⟩
        step with ifft.spec { data := data, exp := tables.exp, log := tables.log } skew pos size
          trunc delta k htab hsk hk hsize htr hlen' hdel hbound (by
            intro u hu1 hu2
            have h := hz (pos.val + u) (by omega) (by omega)
            rw [gs_deref] at h
            exact h) as ⟨e, hse, hfe, hve⟩
        have hlen2 : pos.val + size.val ≤ e.data.val.length := by
          rw [hse.1]
          exact hlen'
        step with copy_block_loop.spec e.data.deref pos size (alloc.vec.Vec.new Std.U16) 0#usize
          (by simp) (by rw [deref_val]; exact hlen2) (by simp) (by intro j hj; simp at hj)
          as ⟨coefs, hcl, hcv⟩
        step as ⟨i4, hi4⟩
        step as ⟨x, hx⟩
        step with novel_basis_eval_loop.spec coefs.deref x tables.exp tables.log 0#u16 0#usize
          htab (by simp) (by simp [novEval]) as ⟨i5, hi5⟩
        simp only [decide_eq_true_eq]
        apply UScalar.eq_of_val_eq
        apply w_inj _ _ (by scalar_tac) (by scalar_tac)
        have hxv : x.val = delta.val + t.val := cast_point i4 x _ (by omega) hi4 hx
        rw [hi5, hvalue, gv_index data _ (by omega), hi3, hxv, deref_val, hcl]
        have h := hve t.val htt
        rw [← show g { data := data, exp := tables.exp, log := tables.log } (pos.val + t.val) =
          gv data (pos.val + t.val) from rfl, ← h]
        exact novEval_congr _ _ _ _ (fun j hj => by
          rw [gs_deref, hcv j hj, gs_deref]
          rfl)
      · step*
    · simp only [hts, decide_false]
      step*
  · step*

end
end
end commonware_verification_reed_solomon.transform_claims
