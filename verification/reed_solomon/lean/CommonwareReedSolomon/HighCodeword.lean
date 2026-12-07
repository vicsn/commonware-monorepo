module
public import CommonwareReedSolomon.HighRate
public import CommonwareReedSolomon.ErasureLocator
public import CommonwareReedSolomon.Derivative

/-! # The high-rate codeword polynomial

The mathematics of the high-rate encoder and decoder, without programs. The codeword of the
originals is the list of values of one polynomial (`IsCodeword`), which exists and is unique.
`encode_math` is why the XOR of the inverse transforms of the chunks of originals holds the
coefficients of that polynomial on the recovery chunk, and `decode_math` is the value that the
decoder's transforms leave at an erased point. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.high_codeword
open commonware_verification_reed_solomon.gf commonware_verification_reed_solomon.novel
open commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.erasure_locator
open commonware_verification_reed_solomon.high_rate
open Polynomial Finset
@[expose] public section
noncomputable section

/-- `f` is the high-rate codeword polynomial of the originals `v`: it has degree below
`N - c`, its value at the point `c + j` is original `j`, and it is zero at the points from
`c + O` up to `N`. Its values at the points below `c` are the recovery elements. -/
def IsCodeword (f : GF[X]) (v : Nat → GF) (c O N : Nat) : Prop :=
  f.degree < (N - c : Nat) ∧ (∀ j < O, eval (w (c + j)) f = v j) ∧
    ∀ x, c + O ≤ x → x < N → eval (w x) f = 0

theorem codeword_unique (f f' : GF[X]) (v : Nat → GF) (c O N : Nat) (hN : N ≤ 65536)
    (h : IsCodeword f v c O N) (h' : IsCodeword f' v c O N) : f = f' := by
  apply eq_of_eval_points f f' (N - c) h.1 h'.1 (Ico c N)
  · intro x hx
    have := mem_Ico.mp hx
    omega
  · rw [Nat.card_Ico]
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx
    by_cases hlt : x < c + O
    · have e : x = c + (x - c) := by omega
      rw [e, h.2.1 _ (by omega), h'.2.1 _ (by omega)]
    · rw [h.2.2 x (by omega) h2, h'.2.2 x (by omega) h2]

theorem codeword_exists (v : Nat → GF) (c O N : Nat) (hN : N ≤ 65536) (hO : c + O ≤ N) :
    ∃ f : GF[X], IsCodeword f v c O N := by
  obtain ⟨p, hp, hv⟩ := interpolate_exists (Ico c N)
    (fun x hx => by have := mem_Ico.mp hx; omega)
    (fun x => if x < c + O then v (x - c) else 0)
  rw [Nat.card_Ico] at hp
  refine ⟨p, hp, ?_, ?_⟩
  · intro j hj
    rw [hv (c + j) (mem_Ico.mpr ⟨by omega, by omega⟩)]
    simp only [show c + j < c + O by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro x h1 h2
    rw [hv x (mem_Ico.mpr ⟨by omega, h2⟩)]
    simp only [show ¬ x < c + O by omega, ↓reduceIte]

theorem codeword_add (f f' : GF[X]) (v v' : Nat → GF) (c O N : Nat)
    (h : IsCodeword f v c O N) (h' : IsCodeword f' v' c O N) :
    IsCodeword (f + f') (fun j => v j + v' j) c O N := by
  refine ⟨lt_of_le_of_lt (degree_add_le _ _) (max_lt h.1 h'.1), ?_, ?_⟩
  · intro j hj
    rw [eval_add, h.2.1 j hj, h'.2.1 j hj]
  · intro x h1 h2
    rw [eval_add, h.2.2 x h1 h2, h'.2.2 x h1 h2, add_zero]

theorem novEval_zero (n x : Nat) : novEval (fun _ => 0) n x = 0 := by
  unfold novEval
  apply sum_eq_zero
  intro j _
  rw [zero_mul]

/-- With degree below the last chunk, the coefficients on the first chunk are the sum of the
coefficients on the others. -/
theorem block_zero (mu kappa P : Nat) (h : mu + kappa ≤ 16) (C : Nat → GF)
    (hdeg : (nov C (2 ^ kappa * 2 ^ mu)).degree < (2 ^ kappa * 2 ^ mu - 2 ^ mu : Nat))
    (hP : P < 2 ^ kappa)
    (hz : ∀ q, P < q → q < 2 ^ kappa → ∀ s < 2 ^ mu, chunkCoeff C mu kappa q s = 0)
    (s : Nat) (hs : s < 2 ^ mu) :
    chunkCoeff C mu kappa 0 s = ∑ q ∈ range P, chunkCoeff C mu kappa (q + 1) s := by
  have h0 := (nov_degree_lt_iff_sum_chunkCoeff C mu kappa h).mp hdeg s hs
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ kappa = Q + 1 := ⟨2 ^ kappa - 1, by omega⟩
  rw [hQ, sum_range_succ'] at h0
  have e : ∑ q ∈ range Q, chunkCoeff C mu kappa (q + 1) s =
      ∑ q ∈ range P, chunkCoeff C mu kappa (q + 1) s := by
    symm
    apply sum_subset
    · intro q hq
      have := mem_range.mp hq
      exact mem_range.mpr (by omega)
    · intro q hq hq'
      have h1 := mem_range.mp hq
      have h2 : ¬ q < P := fun c => hq' (mem_range.mpr c)
      exact hz (q + 1) (by omega) (by omega) s hs
  rw [e, add_comm] at h0
  exact (add_eq_zero _ _).mp h0

/-- The high-rate encoder. If `f` has degree below the last of `2^kappa` chunks of `2^mu`
points and is zero on the chunks after chunk `P`, then the coefficients `D q` that interpolate
`f` on each chunk `q` from `1` to `P` sum to coefficients that evaluate to `f` on chunk
zero. -/
theorem encode_math (mu kappa P : Nat) (h : mu + kappa ≤ 16) (hP : P < 2 ^ kappa) (f : GF[X])
    (hdeg : f.degree < (2 ^ kappa * 2 ^ mu - 2 ^ mu : Nat))
    (hz : ∀ x, (P + 1) * 2 ^ mu ≤ x → x < 2 ^ kappa * 2 ^ mu → eval (w x) f = 0) :
    ∃ D : Nat → Nat → GF,
      (∀ q, 1 ≤ q → q ≤ P → ∀ t < 2 ^ mu,
        novEval (D q) (2 ^ mu) (q * 2 ^ mu + t) = eval (w (q * 2 ^ mu + t)) f) ∧
      ∀ t < 2 ^ mu,
        novEval (fun s => ∑ q ∈ range P, D (q + 1) s) (2 ^ mu) t = eval (w t) f := by
  have hN : 2 ^ kappa * 2 ^ mu ≤ 65536 := by
    have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← pow_add]
    exact this
  obtain ⟨C, hC⟩ := nov_exists f _ hN
    (lt_of_lt_of_le hdeg (Nat.cast_le.mpr (Nat.sub_le _ _)))
  have hx : ∀ q < 2 ^ kappa, ∀ t < 2 ^ mu, q * 2 ^ mu + t < 2 ^ kappa * 2 ^ mu := by
    intro q hq t ht
    have := Nat.mul_le_mul_right (2 ^ mu) (show q + 1 ≤ 2 ^ kappa by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hA : ∀ q < 2 ^ kappa, ∀ t < 2 ^ mu,
      novEval (chunkCoeff C mu kappa q) (2 ^ mu) (q * 2 ^ mu + t) =
        eval (w (q * 2 ^ mu + t)) f := by
    intro q hq t ht
    have hlt := hx q hq t ht
    rw [← novEval_chunk C mu kappa q t h ht, ← nov_eval _ _ _ (by omega), ← hC]
  have hzero : ∀ q, P < q → q < 2 ^ kappa → ∀ s < 2 ^ mu, chunkCoeff C mu kappa q s = 0 := by
    intro q h1 h2
    have hb := hx q h2
    apply novEval_block_inj (chunkCoeff C mu kappa q) (fun _ => 0) (2 ^ mu) (q * 2 ^ mu)
    · have := Nat.mul_le_mul_right (2 ^ mu) (show q + 1 ≤ 2 ^ kappa by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · intro t ht
      rw [hA q h2 t ht, novEval_zero]
      apply hz _ _ (hb t ht)
      have := Nat.mul_le_mul_right (2 ^ mu) (show P + 1 ≤ q by omega)
      omega
  refine ⟨fun q => chunkCoeff C mu kappa q, fun q _ h2 t ht => hA q (by omega) t ht, ?_⟩
  intro t ht
  have h0 := hA 0 (Nat.two_pow_pos kappa) t ht
  rw [Nat.zero_mul, Nat.zero_add] at h0
  rw [← h0]
  apply novEval_congr
  intro s hs
  rw [hC] at hdeg
  exact (block_zero mu kappa P h C hdeg hP hzero s hs).symm

/-- The high-rate decoder at an erased point. Let `c0` interpolate the product of `f` and the
locator of the erased points `E` on `n` points, and let `d` be what the formal derivative
schedule leaves. Then `d` evaluates at an erased point to the value of `f` times the derivative
of the locator. -/
theorem decode_math (n : Nat) (hn : n ≤ 65536) (f : GF[X]) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < n) (hdeg : f.degree < (n - E.card : Nat)) (c0 d : Nat → GF)
    (hc0 : ∀ t < n, novEval c0 n t = eval (w t) (f * loc E))
    (hd : ∀ k < n, d k = c0 k + derivCoeff c0 n k) (i : Nat) (hi : i ∈ E) :
    novEval d n i = eval (w i) f * ∏ j ∈ E.erase i, (w i + w j) := by
  have hi' : i < 65536 := by have := hE i hi; omega
  obtain ⟨G, hG⟩ := nov_exists (f * loc E) n hn (mul_loc_degree_lt f E n hdeg)
  have hcG : ∀ j < n, c0 j = G j := by
    apply novEval_block_inj c0 G n 0 (by omega)
    intro t ht
    rw [Nat.zero_add, hc0 t ht, hG, nov_eval _ _ _ (by omega)]
  have hnov : nov c0 n = f * loc E := by rw [hG]; exact nov_congr _ _ _ hcG
  have hroot : novEval c0 n i = 0 := by
    rw [hc0 i (hE i hi), eval_mul, loc_eval_of_mem E i hi, mul_zero]
  rw [derivative.novEval_derivative_at_root c0 d n i hi' hd hroot,
    ← nov_derivative_eval c0 n i hi', hnov, derivative_mul_loc_eval f E i hi,
    loc_derivative_eval E i hi]

theorem IsCodeword.congr {f : GF[X]} {v v' : Nat → GF} {c O N : Nat} (h : IsCodeword f v c O N)
    (hv : ∀ j < O, v j = v' j) : IsCodeword f v' c O N :=
  ⟨h.1, fun j hj => by rw [h.2.1 j hj, hv j hj], h.2.2⟩

end
end
end commonware_verification_reed_solomon.high_codeword
