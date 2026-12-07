module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Batteries.Data.Nat.Bitwise.Lemmas

/-! # The Walsh-Hadamard transform

`wht k a` is the unnormalized Walsh-Hadamard transform of the first `2^k` values of `a`, over any
commutative ring. This file proves that the radix-2 butterfly layers compute it, also when they
skip blocks of zeros, that applying it twice multiplies by `2^k`, and that it turns the
XOR-convolution into a pointwise product. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.walsh
open Finset
@[expose] public section

variable {R : Type} [CommRing R]

/-! ## Signs -/

/-- The sign that bit `b` contributes: `-1` if it is set in both `i` and `j`. -/
def bsign (i j b : Nat) : R := if i.testBit b && j.testBit b then -1 else 1

/-- `(-1)^popcount(i AND j)`, over the low `k` bits of `i` and `j`. -/
def sign (k i j : Nat) : R := ∏ b ∈ range k, bsign i j b

theorem sign_zero (i j : Nat) : (sign 0 i j : R) = 1 := rfl

theorem sign_succ (k i j : Nat) : (sign (k + 1) i j : R) = sign k i j * bsign i j k :=
  prod_range_succ _ _

/-- `sign` is `-1` to the number of bits below `k` set in both `i` and `j`. -/
theorem sign_eq_pow_card (k i j : Nat) :
    (sign k i j : R) = (-1) ^ #{b ∈ range k | (i &&& j).testBit b} := by
  unfold sign bsign
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  simp only [Nat.testBit_and]

theorem sign_comm (k i j : Nat) : (sign k i j : R) = sign k j i := by
  unfold sign bsign
  simp only [Bool.and_comm]

theorem sign_mod_right (k i j : Nat) : (sign k i (j % 2 ^ k) : R) = sign k i j := by
  unfold sign bsign
  apply prod_congr rfl
  intro b hb
  rw [Nat.testBit_mod_two_pow]
  simp [mem_range.1 hb]

theorem sign_mod_left (k i j : Nat) : (sign k (i % 2 ^ k) j : R) = sign k i j := by
  rw [sign_comm, sign_mod_right, sign_comm]

/-- The sign is a character of XOR in each argument. -/
theorem sign_mul_xor (k i j l : Nat) : (sign k i j * sign k i l : R) = sign k i (j ^^^ l) := by
  unfold sign bsign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  rw [Nat.testBit_xor]
  cases i.testBit b <;> cases j.testBit b <;> cases l.testBit b <;> simp

theorem bsign_of_lt (k i j : Nat) (hj : j < 2 ^ k) : (bsign i j k : R) = 1 := by
  unfold bsign
  rw [Nat.testBit_lt_two_pow hj]
  simp

theorem bsign_two_pow_add (k i j : Nat) (hj : j < 2 ^ k) :
    (bsign i (2 ^ k + j) k : R) = if i.testBit k then -1 else 1 := by
  unfold bsign
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
  simp

theorem sign_two_pow_add (k i j : Nat) : (sign k i (2 ^ k + j) : R) = sign k i j := by
  rw [← sign_mod_right, Nat.add_mod_left, sign_mod_right]

theorem sign_add_two_pow (k i j : Nat) : (sign k (i + 2 ^ k) j : R) = sign k i j := by
  rw [sign_comm, Nat.add_comm, sign_two_pow_add, sign_comm]

theorem sign_sub_two_pow (k i j : Nat) (h : 2 ^ k ≤ i) :
    (sign k (i - 2 ^ k) j : R) = sign k i j := by
  rw [← sign_add_two_pow, Nat.sub_add_cancel h]

/-- Splits a sum over `2^(k+1)` indices into its two halves. -/
theorem sum_range_two_pow_succ (k : Nat) (f : Nat → R) :
    ∑ j ∈ range (2 ^ (k + 1)), f j
      = ∑ j ∈ range (2 ^ k), f j + ∑ j ∈ range (2 ^ k), f (2 ^ k + j) := by
  rw [pow_succ, mul_two, sum_range_add]

/-- A sum of signs vanishes unless the fixed index is zero. -/
theorem sum_sign (k i : Nat) :
    ∑ j ∈ range (2 ^ k), (sign k i j : R) = if i % 2 ^ k = 0 then 2 ^ k else 0 := by
  induction k with
  | zero => simp [sign_zero, Nat.mod_one]
  | succ k ih =>
    rw [sum_range_two_pow_succ]
    have h1 : ∑ j ∈ range (2 ^ k), (sign (k + 1) i j : R) = ∑ j ∈ range (2 ^ k), sign k i j := by
      apply sum_congr rfl
      intro j hj
      rw [sign_succ, bsign_of_lt k i j (mem_range.1 hj), mul_one]
    have h2 : ∑ j ∈ range (2 ^ k), (sign (k + 1) i (2 ^ k + j) : R)
        = (∑ j ∈ range (2 ^ k), sign k i j) * (if i.testBit k then -1 else 1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [sign_succ, bsign_two_pow_add k i j (mem_range.1 hj), sign_two_pow_add]
    rw [h1, h2, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    by_cases hb : i / 2 ^ k % 2 = 1
    · simp [hb]
    · have hb0 : i / 2 ^ k % 2 = 0 := by omega
      rw [hb0]
      by_cases hz : i % 2 ^ k = 0
      · simp [hz, pow_succ, mul_two]
      · simp [hz]

/-! ## The transform -/

/-- The unnormalized Walsh-Hadamard transform on `2^k` points: entry `i` is the sum over
`j < 2^k` of `(-1)^popcount(i AND j) * a j`. -/
def wht (k : Nat) (a : Nat → R) (i : Nat) : R := ∑ j ∈ range (2 ^ k), sign k i j * a j

/-- The transform reads only the first `2^k` values. -/
theorem wht_congr (k : Nat) (a b : Nat → R) (h : ∀ j < 2 ^ k, a j = b j) (i : Nat) :
    wht k a i = wht k b i :=
  sum_congr rfl (fun j hj => by rw [h j (mem_range.1 hj)])

theorem wht_mod (k : Nat) (a : Nat → R) (i : Nat) : wht k a (i % 2 ^ k) = wht k a i :=
  sum_congr rfl (fun j _ => by rw [sign_mod_left])

theorem wht_add (k : Nat) (a b : Nat → R) (i : Nat) :
    wht k (fun j => a j + b j) i = wht k a i + wht k b i := by
  unfold wht
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

theorem wht_smul (k : Nat) (c : R) (a : Nat → R) (i : Nat) :
    wht k (fun j => c * a j) i = c * wht k a i := by
  unfold wht
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by ring)

/-- The rows of the transform are orthogonal. -/
theorem sum_sign_mul_sign (k i l : Nat) (hi : i < 2 ^ k) (hl : l < 2 ^ k) :
    ∑ m ∈ range (2 ^ k), (sign k i m * sign k m l : R) = if i = l then 2 ^ k else 0 := by
  have h : ∀ m ∈ range (2 ^ k), (sign k i m * sign k m l : R) = sign k (i ^^^ l) m := by
    intro m _
    rw [sign_comm k i m, sign_mul_xor, sign_comm]
  rw [sum_congr rfl h, sum_sign, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hi hl)]
  simp only [Nat.xor_eq_zero_iff]

/-- Applying the transform twice multiplies by the number of points. -/
theorem wht_wht (k : Nat) (a : Nat → R) (i : Nat) (hi : i < 2 ^ k) :
    wht k (wht k a) i = 2 ^ k * a i := by
  unfold wht
  simp only [mul_sum]
  rw [sum_comm]
  have h : ∀ j ∈ range (2 ^ k), ∑ m ∈ range (2 ^ k), (sign k i m * (sign k m j * a j) : R)
      = if i = j then 2 ^ k * a j else 0 := by
    intro j hj
    have e : ∑ m ∈ range (2 ^ k), (sign k i m * (sign k m j * a j) : R)
        = (∑ m ∈ range (2 ^ k), sign k i m * sign k m j) * a j := by
      rw [sum_mul]
      exact sum_congr rfl (fun m _ => by ring)
    rw [e, sum_sign_mul_sign k i j hi (mem_range.1 hj)]
    split <;> simp
  rw [sum_congr rfl h, sum_ite_eq]
  simp [hi]

/-- The convolution theorem: the transform of a pointwise product of transforms is `2^k` times
the XOR-convolution. -/
theorem wht_mul_wht (k : Nat) (a b : Nat → R) (i : Nat) (hi : i < 2 ^ k) :
    wht k (fun m => wht k a m * wht k b m) i
      = 2 ^ k * ∑ j ∈ range (2 ^ k), a j * b (i ^^^ j) := by
  have h1 : ∀ m, (sign k i m : R) * (wht k a m * wht k b m)
      = ∑ j ∈ range (2 ^ k), ∑ l ∈ range (2 ^ k), a j * b l * sign k m (i ^^^ j ^^^ l) := by
    intro m
    unfold wht
    rw [sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [← sign_mul_xor, ← sign_mul_xor, sign_comm k i m]
    ring
  unfold wht at h1 ⊢
  rw [sum_congr rfl (fun m _ => h1 m), sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  have h2 : ∀ l ∈ range (2 ^ k),
      ∑ m ∈ range (2 ^ k), (a j * b l * sign k m (i ^^^ j ^^^ l) : R)
        = if i ^^^ j = l then 2 ^ k * (a j * b l) else 0 := by
    intro l hl
    have hx : i ^^^ j ^^^ l < 2 ^ k :=
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hi (mem_range.1 hj)) (mem_range.1 hl)
    have h3 : ∀ m ∈ range (2 ^ k), (sign k m (i ^^^ j ^^^ l) : R) = sign k (i ^^^ j ^^^ l) m :=
      fun m _ => sign_comm _ _ _
    rw [← mul_sum, sum_congr rfl h3, sum_sign, Nat.mod_eq_of_lt hx]
    simp only [Nat.xor_eq_zero_iff]
    split <;> ring
  rw [sum_congr rfl h2, sum_ite_eq]
  simp [Nat.xor_lt_two_pow hi (mem_range.1 hj)]

/-! ## Butterfly layers -/

/-- The radix-2 layer at distance `2^b`: the pair `(x, y)` at positions `i` and `i + 2^b`, where
bit `b` of `i` is clear, becomes `(x + y, x - y)`. -/
def layer (b : Nat) (a : Nat → R) (i : Nat) : R :=
  if i.testBit b then a (i - 2 ^ b) - a i else a i + a (i + 2 ^ b)

/-- The layers at distances `2^b, ..., 2^(b+n-1)`, in this order. -/
def layersFrom (b : Nat) : Nat → (Nat → R) → Nat → R
  | 0, a => a
  | n + 1, a => layer (b + n) (layersFrom b n a)

/-- The layers at distances `1, 2, ..., 2^(k-1)`, in this order. -/
def layers (k : Nat) (a : Nat → R) : Nat → R := layersFrom 0 k a

theorem layersFrom_succ' (b n : Nat) (a : Nat → R) :
    layersFrom b (n + 1) a = layersFrom (b + 1) n (layer b a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show layer (b + (n + 1)) (layersFrom b (n + 1) a) = layer (b + 1 + n) _
    rw [ih, show b + (n + 1) = b + 1 + n by omega]

/-- Two layers at once, as a pass of the transform applies them. -/
theorem layersFrom_add_two (b n : Nat) (a : Nat → R) :
    layersFrom b (n + 2) a = layersFrom (b + 2) n (layer (b + 1) (layer b a)) := by
  rw [layersFrom_succ', layersFrom_succ']

theorem testBit_iff (i b : Nat) : i.testBit b = true ↔ i / 2 ^ b % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem testBit_succ_iff (i b : Nat) : i.testBit (b + 1) = true ↔ i / 2 ^ b / 2 % 2 = 1 := by
  rw [testBit_iff, pow_succ, Nat.div_div_eq_div_mul]

/-- The lower half of a block of `2 * P` positions. -/
theorem div_of_mod_lt (i P : Nat) (h : i % (2 * P) < P) : i / P % 2 = 0 := by
  rw [Nat.mul_comm, Nat.mod_mul] at h
  rcases Nat.mod_two_eq_zero_or_one (i / P) with e | e
  · exact e
  · rw [e, Nat.mul_one] at h
    omega

theorem block_lo (i P : Nat) (hP : 0 < P) (h : i / P % 2 = 0) :
    i / (P * 2) * (P * 2) = i / P * P ∧ (i + P) / P = i / P + 1
      ∧ (i + P) / (P * 2) = i / (P * 2) := by
  have h1 : (i + P) / P = i / P + 1 := Nat.add_div_right i hP
  refine ⟨?_, h1, ?_⟩
  · rw [← Nat.div_div_eq_div_mul]
    obtain ⟨c, hc⟩ : ∃ c, i / P = 2 * c := ⟨i / P / 2, by omega⟩
    rw [hc, Nat.mul_div_cancel_left c (by decide)]
    ring
  · rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
    omega

theorem block_hi (i P : Nat) (hP : 0 < P) (h : i / P % 2 = 1) :
    P ≤ i ∧ i / (P * 2) * (P * 2) + P = i / P * P ∧ (i - P) / P + 1 = i / P
      ∧ (i - P) / (P * 2) = i / (P * 2) := by
  have h0 : P ≤ i := by
    apply Nat.le_of_not_lt
    intro hlt
    rw [Nat.div_eq_of_lt hlt] at h
    omega
  have h1 : (i - P) / P + 1 = i / P := by
    rw [← Nat.add_div_right _ hP, Nat.sub_add_cancel h0]
  refine ⟨h0, ?_, h1, ?_⟩
  · rw [← Nat.div_div_eq_div_mul]
    obtain ⟨c, hc⟩ : ∃ c, i / P = 2 * c + 1 := ⟨i / P / 2, by omega⟩
    rw [hc, show (2 * c + 1) / 2 = c by omega]
    ring
  · rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    omega

/-- The layer on the lower half of a block: `i` with `i % (2 * 2^b) < 2^b`. -/
theorem layer_lo (b : Nat) (a : Nat → R) (i : Nat) (h : i % (2 * 2 ^ b) < 2 ^ b) :
    layer b a i = a i + a (i + 2 ^ b) := by
  have h0 := div_of_mod_lt i _ h
  have : ¬ i.testBit b = true := by rw [testBit_iff]; omega
  simp [layer, this]

/-- The layer on the upper half of a block: `i + 2^b` with `i % (2 * 2^b) < 2^b`. -/
theorem layer_hi (b : Nat) (a : Nat → R) (i : Nat) (h : i % (2 * 2 ^ b) < 2 ^ b) :
    layer b a (i + 2 ^ b) = a i - a (i + 2 ^ b) := by
  have h0 := div_of_mod_lt i _ h
  have h1 := (block_lo i _ (Nat.two_pow_pos b) h0).2.1
  have : (i + 2 ^ b).testBit b = true := by rw [testBit_iff]; omega
  simp [layer, this]

/-- Two layers on the four entries `o + c * 2^b` that one radix-4 butterfly combines, for `o` in
the first quarter of a block of `4 * 2^b` positions. -/
theorem layer_layer (b : Nat) (a : Nat → R) (o : Nat) (h : o % (4 * 2 ^ b) < 2 ^ b) :
    layer (b + 1) (layer b a) o
        = (a o + a (o + 2 ^ b)) + (a (o + 2 * 2 ^ b) + a (o + 3 * 2 ^ b))
      ∧ layer (b + 1) (layer b a) (o + 2 ^ b)
        = (a o - a (o + 2 ^ b)) + (a (o + 2 * 2 ^ b) - a (o + 3 * 2 ^ b))
      ∧ layer (b + 1) (layer b a) (o + 2 * 2 ^ b)
        = (a o + a (o + 2 ^ b)) - (a (o + 2 * 2 ^ b) + a (o + 3 * 2 ^ b))
      ∧ layer (b + 1) (layer b a) (o + 3 * 2 ^ b)
        = (a o - a (o + 2 ^ b)) - (a (o + 2 * 2 ^ b) - a (o + 3 * 2 ^ b)) := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  generalize hPd : 2 ^ b = P at *
  have hq : o / P % 4 = 0 := by
    rw [Nat.mul_comm, Nat.mod_mul] at h
    have : o / P % 4 = 0 ∨ 1 ≤ o / P % 4 := by omega
    rcases this with e | e
    · exact e
    · have := Nat.mul_le_mul_left P e
      omega
  have d1 : (o + P) / P = o / P + 1 := Nat.add_div_right o hP
  have d2 : (o + 2 * P) / P = o / P + 2 := Nat.add_mul_div_right o 2 hP
  have d3 : (o + 3 * P) / P = o / P + 3 := Nat.add_mul_div_right o 3 hP
  have t0 : ∀ x, x.testBit b = true ↔ x / P % 2 = 1 := fun x => by rw [testBit_iff, hPd]
  have t1 : ∀ x, x.testBit (b + 1) = true ↔ x / P / 2 % 2 = 1 :=
    fun x => by rw [testBit_succ_iff, hPd]
  have b00 : ¬ o.testBit b = true := by rw [t0]; omega
  have b01 : ¬ o.testBit (b + 1) = true := by rw [t1]; omega
  have b10 : (o + P).testBit b = true := by rw [t0]; omega
  have b11 : ¬ (o + P).testBit (b + 1) = true := by rw [t1]; omega
  have b20 : ¬ (o + 2 * P).testBit b = true := by rw [t0]; omega
  have b21 : (o + 2 * P).testBit (b + 1) = true := by rw [t1]; omega
  have b30 : (o + 3 * P).testBit b = true := by rw [t0]; omega
  have b31 : (o + 3 * P).testBit (b + 1) = true := by rw [t1]; omega
  have e1 : 2 ^ (b + 1) = 2 * P := by rw [pow_succ, hPd, Nat.mul_comm]
  have s1 : o + 2 * P + P = o + 3 * P := by omega
  have s2 : o + P + 2 * P = o + 3 * P := by omega
  have s3 : o + 2 * P - 2 * P = o := by omega
  have s4 : o + 3 * P - 2 * P = o + P := by omega
  have s5 : o + P - P = o := by omega
  have s6 : o + 3 * P - P = o + 2 * P := by omega
  simp [layer, hPd, e1, b00, b01, b10, b11, b20, b21, b30, b31, s1, s2, s3, s4, s5, s6]

/-! ## The layers compute the transform -/

/-- The transform of each aligned block of `2^k` values. -/
def whtBlocks (k : Nat) (a : Nat → R) (i : Nat) : R :=
  ∑ j ∈ range (2 ^ k), sign k i j * a (i / 2 ^ k * 2 ^ k + j)

theorem whtBlocks_zero (a : Nat → R) : whtBlocks 0 a = a := by
  funext i
  simp [whtBlocks, sign_zero]

theorem whtBlocks_succ (k : Nat) (a : Nat → R) :
    whtBlocks (k + 1) a = layer k (whtBlocks k a) := by
  funext i
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold whtBlocks layer
  rw [sum_range_two_pow_succ, pow_succ]
  have h1 : ∀ B, ∑ j ∈ range (2 ^ k), (sign (k + 1) i j * a (B + j) : R)
      = ∑ j ∈ range (2 ^ k), sign k i j * a (B + j) := by
    intro B
    apply sum_congr rfl
    intro j hj
    rw [sign_succ, bsign_of_lt k i j (mem_range.1 hj), mul_one]
  have h2 : ∀ B, ∑ j ∈ range (2 ^ k), (sign (k + 1) i (2 ^ k + j) * a (B + (2 ^ k + j)) : R)
      = (if i.testBit k then -1 else 1) * ∑ j ∈ range (2 ^ k), sign k i j * a (B + 2 ^ k + j) := by
    intro B
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [sign_succ, bsign_two_pow_add k i j (mem_range.1 hj), sign_two_pow_add, Nat.add_assoc]
    ring
  rw [h1, h2]
  by_cases hb : i.testBit k = true
  · obtain ⟨g0, g1, g2, _⟩ := block_hi i _ hP ((testBit_iff i k).1 hb)
    have e : (i - 2 ^ k) / 2 ^ k * 2 ^ k = i / (2 ^ k * 2) * (2 ^ k * 2) := by
      have : ((i - 2 ^ k) / 2 ^ k + 1) * 2 ^ k = i / 2 ^ k * 2 ^ k := by rw [g2]
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    simp only [hb, ↓reduceIte, e, ← g1, sign_sub_two_pow k i _ g0]
    ring
  · have hb0 : i / 2 ^ k % 2 = 0 := by
      have := (testBit_iff i k).not.1 hb
      omega
    obtain ⟨g1, g2, _⟩ := block_lo i _ hP hb0
    simp only [hb, g1, g2, Nat.add_mul, Nat.one_mul, sign_add_two_pow]
    simp

/-- The layers at distances `1, ..., 2^(k-1)` transform every aligned block of `2^k` values. -/
theorem layers_eq_whtBlocks (k : Nat) (a : Nat → R) : layers k a = whtBlocks k a := by
  induction k with
  | zero => rw [whtBlocks_zero]; rfl
  | succ k ih =>
    show layer (0 + k) (layersFrom 0 k a) = _
    rw [whtBlocks_succ, ← ih, Nat.zero_add]
    rfl

/-- The layers at distances `1, ..., 2^(k-1)` compute the transform on `2^k` points. -/
theorem layers_eq_wht (k : Nat) (a : Nat → R) (i : Nat) (hi : i < 2 ^ k) :
    layers k a i = wht k a i := by
  rw [layers_eq_whtBlocks]
  unfold whtBlocks wht
  rw [Nat.div_eq_of_lt hi]
  simp

/-! ## Skipping blocks of zeros -/

/-- Every block of `B` positions that starts at or after `m` holds zeros. -/
def ZeroFrom (B m : Nat) (a : Nat → R) : Prop := ∀ j, m ≤ j / B * B → a j = 0

theorem zeroFrom_one (m : Nat) (a : Nat → R) (h : ∀ j, m ≤ j → a j = 0) : ZeroFrom 1 m a := by
  intro j hj
  rw [Nat.div_one, Nat.mul_one] at hj
  exact h j hj

/-- Larger aligned blocks start no later. -/
theorem ZeroFrom.mono {B m : Nat} {a : Nat → R} (h : ZeroFrom B m a) (c : Nat) :
    ZeroFrom (B * c) m a := by
  intro j hj
  apply h j
  apply Nat.le_trans hj
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm B c, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right B (Nat.div_mul_le_self _ _)

/-- A layer inside the blocks keeps the zero blocks zero. -/
theorem ZeroFrom.layer {m : Nat} {a : Nat → R} (b c : Nat)
    (h : ZeroFrom (2 ^ (b + 1) * c) m a) : ZeroFrom (2 ^ (b + 1) * c) m (layer b a) := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  intro j hj
  rw [pow_succ] at h hj
  unfold walsh.layer
  by_cases hb : j.testBit b = true
  · obtain ⟨_, _, _, g⟩ := block_hi j _ hP ((testBit_iff j b).1 hb)
    have e : (j - 2 ^ b) / (2 ^ b * 2 * c) = j / (2 ^ b * 2 * c) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul j, g]
    simp only [hb, ↓reduceIte]
    rw [h j hj, h (j - 2 ^ b) (by rw [e]; exact hj)]
    simp
  · have hb0 : j / 2 ^ b % 2 = 0 := by
      have := (testBit_iff j b).not.1 hb
      omega
    obtain ⟨_, _, g⟩ := block_lo j _ hP hb0
    have e : (j + 2 ^ b) / (2 ^ b * 2 * c) = j / (2 ^ b * 2 * c) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul j, g]
    simp only [hb]
    rw [h j hj, h (j + 2 ^ b) (by rw [e]; exact hj)]
    simp

/-- The layer at distance `2^b` that skips the blocks of `2^(b+1)` positions starting at or after
`m`. -/
def layerT (b m : Nat) (a : Nat → R) (i : Nat) : R :=
  if m ≤ i / 2 ^ (b + 1) * 2 ^ (b + 1) then a i else layer b a i

/-- The layers at distances `2^b` and `2^(b+1)` that skip the blocks of `2^(b+2)` positions
starting at or after `m`. -/
def passT (b m : Nat) (a : Nat → R) (i : Nat) : R :=
  if m ≤ i / 2 ^ (b + 2) * 2 ^ (b + 2) then a i else layer (b + 1) (layer b a) i

theorem layerT_eq (b m : Nat) (a : Nat → R) (h : ZeroFrom (2 ^ (b + 1)) m a) :
    layerT b m a = layer b a := by
  funext i
  unfold layerT
  split
  · rename_i hi
    have h' : ZeroFrom (2 ^ (b + 1) * 1) m a := by rwa [Nat.mul_one]
    have := ZeroFrom.layer b 1 h'
    rw [Nat.mul_one] at this
    rw [h i hi, this i hi]
  · rfl

theorem passT_eq (b m : Nat) (a : Nat → R) (h : ZeroFrom (2 ^ (b + 2)) m a) :
    passT b m a = layer (b + 1) (layer b a) := by
  funext i
  unfold passT
  split
  · rename_i hi
    have e : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := by rw [pow_succ]
    have h1 : ZeroFrom (2 ^ (b + 1) * 2) m a := by rwa [← e]
    have h2 := ZeroFrom.layer b 2 h1
    rw [← e] at h2
    have h3 : ZeroFrom (2 ^ (b + 1 + 1) * 1) m (layer b a) := by rwa [Nat.mul_one]
    have h4 := ZeroFrom.layer (b + 1) 1 h3
    rw [Nat.mul_one] at h4
    rw [h i hi, h4 i hi]
  · rfl

/-- The schedule of the transform: `n` layers from distance `2^b`, two per pass, with one
single layer last if `n` is odd, skipping the blocks that start at or after `m`. -/
def fwhtFrom (m : Nat) : Nat → Nat → (Nat → R) → Nat → R
  | 0, _, a => a
  | 1, b, a => layerT b m a
  | n + 2, b, a => fwhtFrom m n (b + 2) (passT b m a)

theorem fwhtFrom_eq (m n : Nat) : ∀ (b : Nat) (a : Nat → R), ZeroFrom (2 ^ b) m a →
    fwhtFrom m n b a = layersFrom b n a := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b a h
    match n with
    | 0 => rfl
    | 1 =>
      have h1 := h.mono 2
      rw [← pow_succ] at h1
      show layerT b m a = layer (b + 0) a
      rw [layerT_eq b m a h1]
      rfl
    | n + 2 =>
      have h1 := h.mono 4
      have e : 2 ^ b * 4 = 2 ^ (b + 2) := by rw [pow_succ, pow_succ, Nat.mul_assoc]
      have e2 : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := by rw [pow_succ]
      rw [e] at h1
      show fwhtFrom m n (b + 2) (passT b m a) = _
      rw [passT_eq b m a h1, layersFrom_add_two]
      apply ih n (by omega)
      have h2 : ZeroFrom (2 ^ (b + 1) * 2) m a := by rwa [← e2]
      have h3 := ZeroFrom.layer b 2 h2
      rw [← e2] at h3
      have h4 : ZeroFrom (2 ^ (b + 1 + 1) * 1) m (layer b a) := by rwa [Nat.mul_one]
      have h5 := ZeroFrom.layer (b + 1) 1 h4
      rwa [Nat.mul_one] at h5

/-- The truncated schedule computes the transform when the entries at and after `m` are zero. -/
theorem fwhtFrom_eq_wht (k m : Nat) (a : Nat → R) (h : ∀ j, m ≤ j → a j = 0) (i : Nat)
    (hi : i < 2 ^ k) : fwhtFrom m k 0 a i = wht k a i := by
  rw [fwhtFrom_eq m k 0 a (by rw [pow_zero]; exact zeroFrom_one m a h)]
  exact layers_eq_wht k a i hi

/-! ## Arrays of `2^k` entries -/

theorem add_two_pow_lt (i b k : Nat) (hb : b < k) (hi : i < 2 ^ k) (h : i / 2 ^ b % 2 = 0) :
    i + 2 ^ b < 2 ^ k := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have e : 2 ^ k = 2 * 2 ^ (k - b - 1) * 2 ^ b := by
    rw [Nat.mul_comm 2, ← pow_succ, ← pow_add]
    congr 1
    omega
  rw [e] at hi ⊢
  have h1 := (Nat.div_lt_iff_lt_mul hP).2 hi
  apply (Nat.div_lt_iff_lt_mul hP).1
  rw [Nat.add_div_right i hP]
  omega

/-- A layer below `2^k` reads only entries below `2^k`. -/
theorem layer_congr (b k : Nat) (hb : b < k) (a a' : Nat → R) (h : ∀ j < 2 ^ k, a j = a' j)
    (i : Nat) (hi : i < 2 ^ k) : layer b a i = layer b a' i := by
  unfold layer
  by_cases ht : i.testBit b = true
  · simp only [ht, ↓reduceIte]
    rw [h i hi, h (i - 2 ^ b) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  · have h0 : i / 2 ^ b % 2 = 0 := by
      have := (testBit_iff i b).not.1 ht
      omega
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rw [h i hi, h (i + 2 ^ b) (add_two_pow_lt i b k hb hi h0)]

theorem layerT_congr (b k m : Nat) (hb : b < k) (a a' : Nat → R) (h : ∀ j < 2 ^ k, a j = a' j)
    (i : Nat) (hi : i < 2 ^ k) : layerT b m a i = layerT b m a' i := by
  unfold layerT
  rw [h i hi, layer_congr b k hb a a' h i hi]

theorem passT_congr (b k m : Nat) (hb : b + 1 < k) (a a' : Nat → R)
    (h : ∀ j < 2 ^ k, a j = a' j) (i : Nat) (hi : i < 2 ^ k) : passT b m a i = passT b m a' i := by
  unfold passT
  rw [h i hi, layer_congr (b + 1) k hb _ _ (layer_congr b k (by omega) a a' h) i hi]

/-- The schedule on `2^k` entries reads only those entries. -/
theorem fwhtFrom_congr (k m n : Nat) : ∀ (b : Nat) (a a' : Nat → R), b + n ≤ k →
    (∀ j < 2 ^ k, a j = a' j) → ∀ i < 2 ^ k, fwhtFrom m n b a i = fwhtFrom m n b a' i := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b a a' hb h
    match n with
    | 0 => exact h
    | 1 => exact layerT_congr b k m (by omega) a a' h
    | n + 2 =>
      exact ih n (by omega) (b + 2) _ _ (by omega) (passT_congr b k m (by omega) a a' h)

/-- The truncated schedule on an array of `2^k` entries computes the transform when the entries
from `m` on are zero. -/
theorem fwhtFrom_eq_wht' (k m : Nat) (a : Nat → R) (h : ∀ j, m ≤ j → j < 2 ^ k → a j = 0)
    (i : Nat) (hi : i < 2 ^ k) : fwhtFrom m k 0 a i = wht k a i := by
  have e : ∀ j < 2 ^ k, a j = (fun j => if j < 2 ^ k then a j else 0) j := by
    intro j hj
    simp [hj]
  rw [fwhtFrom_congr k m k 0 _ _ (by omega) e i hi, wht_congr k _ _ e]
  apply fwhtFrom_eq_wht k m _ _ i hi
  intro j hj
  by_cases hl : j < 2 ^ k
  · simp [hl, h j hj hl]
  · simp [hl]

end
end commonware_verification_reed_solomon.walsh
