module
public import CommonwareReedSolomon.NovelDerivative
public import CommonwareReedSolomon.Scalar

/-! # The schedule of the formal derivative

Production's `formal_derivative` (`engine/transform.rs`), run on one element per shard, adds to
every coefficient the coefficients `k + 2^b` over the clear bits `b` of `k`. In the novel basis
that is the polynomial plus its derivative, so at a root of the polynomial it is the derivative.
Proves the claim `formal_derivative_is_coefficientwise`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.derivative
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.algebra
open commonware_verification_reed_solomon.gf commonware_verification_reed_solomon.novel
open commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.reference commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.formal.environment.model.elements.Elements.Insts
open Polynomial Finset
@[expose] public section
noncomputable section

/-! ## The passes, on coefficients -/

/-- Coefficient `k` after passes `1..=m` of the reference schedule on `n` coefficients `c`: the
pass at `i` adds coefficient `k + 2^b` to coefficient `k` when `2^b` is the lowest set bit of `i`
and `k` is one of the `2^b` indices below `i`. So after pass `m` the clear bits `b` of `k` that have
been added are those with `k / 2^b < m / 2^b`. -/
def partialDeriv (c : Nat → GF) (n m k : Nat) : GF :=
  c k + ∑ b ∈ (range 16).filter
    (fun b => k.testBit b = false ∧ k + 2 ^ b < n ∧ k / 2 ^ b < m / 2 ^ b), c (k + 2 ^ b)

theorem partialDeriv_of_le (c : Nat → GF) (n m k : Nat) (h : m ≤ k) :
    partialDeriv c n m k = c k := by
  unfold partialDeriv
  rw [filter_false_of_mem, sum_empty, add_zero]
  intro b _ hb
  have := Nat.div_le_div_right (c := 2 ^ b) h
  omega

theorem partialDeriv_zero (c : Nat → GF) (n k : Nat) : partialDeriv c n 0 k = c k :=
  partialDeriv_of_le c n 0 k (Nat.zero_le k)

/-- After the last pass every clear bit has been added. -/
theorem partialDeriv_last (c : Nat → GF) (n k : Nat) :
    partialDeriv c n (n - 1) k = c k + derivCoeff c n k := by
  unfold partialDeriv derivCoeff
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro b _
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    have h1 : (k + 2 ^ b) / 2 ^ b ≤ (n - 1) / 2 ^ b := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (Nat.two_pow_pos b)] at h1
    omega

/-- A number is a power of two times an odd number in one way only. -/
theorem odd_part_unique (a b x y : Nat) (h : 2 ^ a * (2 * x + 1) = 2 ^ b * (2 * y + 1)) :
    a = b := by
  have key : ∀ a b x y : Nat, a < b → 2 ^ a * (2 * x + 1) ≠ 2 ^ b * (2 * y + 1) := by
    intro a b x y hab h
    obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
    rw [pow_add, pow_add, mul_assoc, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
    have : 2 ^ 1 * (2 ^ d * (2 * y + 1)) = 2 * (2 ^ d * (2 * y + 1)) := by ring
    omega
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (key a b x y h1)
  · exact h1
  · exact absurd h.symm (key b a y x h1)

theorem exists_odd_part (i : Nat) (h : 0 < i) : ∃ t q, i = 2 ^ t * (2 * q + 1) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hodd : i % 2 = 1
    · exact ⟨0, i / 2, by omega⟩
    · obtain ⟨t, q, hq⟩ := ih (i / 2) (by omega) (by omega)
      refine ⟨t + 1, q, ?_⟩
      rw [pow_succ, mul_assoc, Nat.mul_left_comm, ← hq]
      omega

/-- The indices that the pass at `2^t * (2 * q + 1)` changes. -/
def InPass (n t q k : Nat) : Prop :=
  2 ^ t * (2 * q) ≤ k ∧ k < 2 ^ t * (2 * q + 1) ∧ k + 2 ^ t < n

instance (n t q k : Nat) : Decidable (InPass n t q k) := by unfold InPass; infer_instance

theorem div_of_inPass {n t q k : Nat} (h : InPass n t q k) : k / 2 ^ t = 2 * q := by
  have hp := Nat.two_pow_pos t
  rw [Nat.div_eq_iff hp]
  obtain ⟨h1, h2, _⟩ := h
  have : 2 ^ t * (2 * q + 1) = 2 * q * 2 ^ t + 2 ^ t := by ring
  have : 2 ^ t * (2 * q) = 2 * q * 2 ^ t := by ring
  omega

theorem div_pred (m t q : Nat) (hm : m + 1 = 2 ^ t * (2 * q + 1)) : m / 2 ^ t = 2 * q := by
  have hp := Nat.two_pow_pos t
  rw [Nat.div_eq_iff hp]
  have : 2 ^ t * (2 * q + 1) = 2 * q * 2 ^ t + 2 ^ t := by ring
  omega

/-- What the pass at `m + 1` adds, bit by bit. -/
theorem pass_bits (n m t q k b : Nat) (hm : m + 1 = 2 ^ t * (2 * q + 1)) :
    (k.testBit b = false ∧ k + 2 ^ b < n ∧ k / 2 ^ b < (m + 1) / 2 ^ b) ↔
      (k.testBit b = false ∧ k + 2 ^ b < n ∧ k / 2 ^ b < m / 2 ^ b) ∨
        (b = t ∧ InPass n t q k) := by
  have hp := Nat.two_pow_pos b
  have hsucc := @Nat.succ_div m (2 ^ b)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hlt : k / 2 ^ b < m / 2 ^ b
    · exact Or.inl ⟨h1, h2, hlt⟩
    · right
      by_cases hd : 2 ^ b ∣ m + 1
      · simp only [hd, ↓reduceIte] at hsucc
        have hk : k / 2 ^ b + 1 = (m + 1) / 2 ^ b := by omega
        obtain ⟨z, hz⟩ := hd
        have hz' : (m + 1) / 2 ^ b = z := by rw [hz]; exact Nat.mul_div_cancel_left z hp
        obtain ⟨y, hy⟩ : ∃ y, z = 2 * y + 1 := ⟨k / 2 ^ b / 2, by omega⟩
        subst hy
        have hbt : b = t := odd_part_unique b t y q (by rw [← hz, hm])
        subst hbt
        have hyq : y = q := by
          have := Nat.eq_of_mul_eq_mul_left hp (hz.symm.trans hm)
          omega
        subst hyq
        refine ⟨rfl, ?_⟩
        have hkd : k / 2 ^ b = 2 * y := by omega
        rw [Nat.div_eq_iff hp] at hkd
        have e1 : 2 ^ b * (2 * y + 1) = 2 * y * 2 ^ b + 2 ^ b := by ring
        have e2 : 2 ^ b * (2 * y) = 2 * y * 2 ^ b := by ring
        refine ⟨by omega, by omega, h2⟩
      · simp only [hd, ↓reduceIte] at hsucc
        omega
  · rintro (⟨h1, h2, h3⟩ | ⟨rfl, hin⟩)
    · exact ⟨h1, h2, by have := Nat.div_le_div_right (c := 2 ^ b) (Nat.le_succ m); omega⟩
    · have hk := div_of_inPass hin
      have hd : (m + 1) / 2 ^ b = 2 * q + 1 := by
        rw [hm]; exact Nat.mul_div_cancel_left _ hp
      exact ⟨by omega, hin.2.2, by omega⟩

/-- The pass at `m + 1 = 2^t * (2 * q + 1)` adds coefficient `k + 2^t` to the `2^t` coefficients
below it, where that is below `n`. It reads coefficients that no earlier pass changed. -/
theorem partialDeriv_succ (c : Nat → GF) (n m t q k : Nat) (ht : t < 16)
    (hm : m + 1 = 2 ^ t * (2 * q + 1)) :
    partialDeriv c n (m + 1) k =
      if InPass n t q k then partialDeriv c n m k + c (k + 2 ^ t) else partialDeriv c n m k := by
  unfold partialDeriv
  by_cases hin : InPass n t q k
  · simp only [hin, ↓reduceIte]
    rw [add_assoc]
    congr 1
    have hnot : t ∉ (range 16).filter
        (fun b => k.testBit b = false ∧ k + 2 ^ b < n ∧ k / 2 ^ b < m / 2 ^ b) := by
      rw [mem_filter]
      rintro ⟨_, _, _, h3⟩
      have := div_of_inPass hin
      have := div_pred m t q hm
      omega
    refine Eq.trans ?_ (add_comm _ _)
    rw [← sum_insert (f := fun b => c (k + 2 ^ b)) hnot]
    apply sum_congr _ (fun _ _ => rfl)
    ext b
    rw [mem_filter, mem_insert, mem_filter, pass_bits n m t q k b hm, mem_range]
    constructor
    · rintro ⟨hb, h | h⟩
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl h.1
    · rintro (h | ⟨hb, h⟩)
      · exact ⟨by omega, Or.inr ⟨h, hin⟩⟩
      · exact ⟨hb, Or.inl h⟩
  · simp only [hin, ↓reduceIte]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro b _
    rw [pass_bits n m t q k b hm]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h.2 hin
    · exact Or.inl

/-- The three passes after a multiple of four, which the leaf of a block runs together. -/
theorem partialDeriv_leaf (c : Nat → GF) (n j k : Nat) (hn : 4 * j + 4 ≤ n) :
    partialDeriv c n (4 * j + 3) k =
      if k = 4 * j then partialDeriv c n (4 * j) k + c (4 * j + 1) + c (4 * j + 2)
      else if k = 4 * j + 1 then partialDeriv c n (4 * j) k + c (4 * j + 3)
      else if k = 4 * j + 2 then partialDeriv c n (4 * j) k + c (4 * j + 3)
      else partialDeriv c n (4 * j) k := by
  have h1 : InPass n 0 (2 * j) k ↔ k = 4 * j := by
    simp only [InPass, pow_zero, one_mul]; omega
  have h2 : InPass n 1 j k ↔ k = 4 * j ∨ k = 4 * j + 1 := by
    simp only [InPass, pow_one]; omega
  have h3 : InPass n 0 (2 * j + 1) k ↔ k = 4 * j + 2 := by
    simp only [InPass, pow_zero, one_mul]; omega
  rw [partialDeriv_succ c n (4 * j + 2) 0 (2 * j + 1) k (by omega)
      (by simp only [pow_zero, one_mul]; omega),
    partialDeriv_succ c n (4 * j + 1) 1 j k (by omega) (by simp only [pow_one]; omega),
    partialDeriv_succ c n (4 * j) 0 (2 * j) k (by omega)
      (by simp only [pow_zero, one_mul]; omega)]
  simp only [h1, h2, h3, pow_zero, pow_one]
  by_cases k0 : k = 4 * j
  · subst k0
    have e1 : ¬ (4 * j = 4 * j + 2) := by omega
    simp only [e1, ↓reduceIte, true_or]
  · by_cases k1 : k = 4 * j + 1
    · subst k1
      have e1 : ¬ (4 * j + 1 = 4 * j + 2) := by omega
      simp only [e1, k0, ↓reduceIte, or_true]
    · by_cases k2 : k = 4 * j + 2
      · subst k2
        simp only [k0, k1, ↓reduceIte, or_self]
        rfl
      · simp only [k0, k1, k2, ↓reduceIte, or_self]

/-! ## The lowest set bit -/

/-- `i & !(i - 1)` is the lowest set bit of `i`, in a word of `N` bits. -/
theorem lowest_bit (N i t q : Nat) (hi : i < 2 ^ N) (h : i = 2 ^ t * (2 * q + 1)) :
    i &&& (2 ^ N - 1 - (i - 1)) = 2 ^ t := by
  have hp := Nat.two_pow_pos t
  have htN : t < N := by
    by_contra hc
    have : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ t ≤ 2 ^ t * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hi1 : i - 1 = 2 ^ t * (2 * q) + (2 ^ t - 1) := by
    have : 2 ^ t * (2 * q + 1) = 2 ^ t * (2 * q) + 2 ^ t := by ring
    omega
  have hi0 : i = 2 ^ t * (2 * q + 1) + 0 := by omega
  have e : 2 ^ N - 1 - (i - 1) = 2 ^ N - (i - 1 + 1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_sub_succ (by omega), hi1,
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  conv_lhs => rw [hi0, Nat.testBit_two_pow_mul_add _ hp]
  rcases Nat.lt_trichotomy j t with hj | hj | hj
  · have : ¬ t = j := by omega
    simp [hj, this]
  · subst hj
    have hN : j < N := htN
    simp [hN]
  · obtain ⟨d, rfl⟩ : ∃ d, j = t + 1 + d := ⟨j - t - 1, by omega⟩
    have h1 : ¬ t + 1 + d < t := by omega
    have h2 : ¬ t = t + 1 + d := by omega
    have h3 : t + 1 + d - t = d + 1 := by omega
    have h4 : (2 * q + 1) / 2 = 2 * q / 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.testBit_succ, h4, decide_false]
    cases (2 * q / 2).testBit d <;> simp

/-! ## The schedule on one element per shard -/

/-- Element `k` of a list of elements, as an element of the field. -/
def lel (l : List Std.U16) (k : Nat) : GF := w (l[k]!).val

theorem lel_getElem (l : List Std.U16) (k : Nat) (h : k < l.length) :
    w (l[k]).val = lel l k := by
  simp [lel, List.getElem?_eq_getElem h]

theorem lel_set (l : List Std.U16) (i k : Nat) (x : Std.U16) (hi : i < l.length) :
    lel (l.set i x) k = if k = i then w x.val else lel l k := by
  unfold lel
  by_cases h : k = i
  · subst h; simp [hi]
  · have h' : ¬ i = k := fun e => h e.symm
    simp [h, h']

/-- The model's `ShardXor`. -/
abbrev Inst : engine.transform.ShardXor formal.environment.model.elements.Elements :=
  Commonware_verification_reed_solomonEngineTransformShardXor

/-- What the schedule leaves alone: the tables and the number of shards. -/
def Frame (e r : formal.environment.model.elements.Elements) : Prop :=
  r.exp = e.exp ∧ r.log = e.log ∧ r.data.val.length = e.data.val.length

theorem Frame.refl (e : formal.environment.model.elements.Elements) : Frame e e := ⟨rfl, rfl, rfl⟩

theorem Frame.trans {a b c : formal.environment.model.elements.Elements} (h1 : Frame a b) (h2 : Frame b c) :
    Frame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem xor_range_loop.spec (data : Slice Std.U16) (x y count i : Std.Usize)
    (hxy : x.val + count.val ≤ y.val) (hy : y.val + count.val ≤ data.val.length)
    (hi : i.val ≤ count.val) :
    formal.environment.model.elements.xor_range_loop data x y count i ⦃ s =>
      s.val.length = data.val.length ∧ ∀ k, lel s.val k =
        if x.val + i.val ≤ k ∧ k < x.val + count.val
        then lel data.val k + lel data.val (k - x.val + y.val) else lel data.val k ⦄ := by
  unfold formal.environment.model.elements.xor_range_loop
  split
  · have hlt : i.val < count.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨value, hvalue⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨s, hs⟩
    step as ⟨i5, hi5⟩
    have hlen : s.val.length = data.val.length := by rw [hs]; simp
    have h2lt : i2.val < data.val.length := by omega
    refine WP.spec_mono (xor_range_loop.spec s x y count i5 hxy (by omega) (by omega)) ?_
    rintro r ⟨hr1, hr2⟩
    refine ⟨by omega, ?_⟩
    intro k
    rw [hr2 k, hs]
    simp only [Slice.set_val_eq]
    rw [lel_set _ _ _ _ h2lt, lel_set _ _ _ _ h2lt]
    have hv4 : w i4.val = lel data.val (x.val + i.val) + lel data.val (y.val + i.val) := by
      rw [hi4, UScalar.val_xor, w_xor, hi3, hvalue, lel_getElem, lel_getElem, hi2, hi1]
    by_cases hk : k = x.val + i.val
    · subst hk
      have a1 : ¬ (x.val + i5.val ≤ x.val + i.val) := by omega
      have a3 : x.val + i.val < x.val + count.val := by omega
      have e3 : x.val + i.val - x.val + y.val = y.val + i.val := by omega
      simp only [a1, a3, e3, hi2, hv4, le_refl, false_and, and_self, ↓reduceIte]
    · by_cases h1 : x.val + i5.val ≤ k
      · by_cases h2 : k < x.val + count.val
        · have a1 : x.val + i.val ≤ k := by omega
          have a3 : ¬ (k - x.val + y.val = x.val + i.val) := by omega
          simp only [h1, h2, a1, a3, hk, hi2, and_self, ↓reduceIte]
        · simp only [h2, hk, hi2, and_false, ↓reduceIte]
      · have a1 : ¬ (x.val + i.val ≤ k) := by omega
        simp only [h1, a1, hk, hi2, false_and, ↓reduceIte]
  · simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    intro k
    have e : ¬ (x.val + i.val ≤ k ∧ k < x.val + count.val) := by scalar_tac
    simp only [e, ↓reduceIte]
termination_by count.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem shard_count.spec (e : formal.environment.model.elements.Elements) :
    Inst.shard_count e ⦃ r => r.val = e.data.val.length ⦄ := by
  dsimp only
  unfold Commonware_verification_reed_solomonEngineTransformShardXor.shard_count
  simp

@[step] theorem xor_within.spec (e : formal.environment.model.elements.Elements) (x y count : Std.Usize)
    (hxy : x.val + count.val ≤ y.val) (hy : y.val + count.val ≤ e.data.val.length) :
    Inst.xor_within e x y count ⦃ r => Frame e r ∧ ∀ k, lel r.data.val k =
      if x.val ≤ k ∧ k < x.val + count.val
      then lel e.data.val k + lel e.data.val (k - x.val + y.val) else lel e.data.val k ⦄ := by
  dsimp only
  unfold Commonware_verification_reed_solomonEngineTransformShardXor.xor_within
  simp only [formal.environment.model.elements.xor_range, alloc.vec.Vec.deref_mut]
  have hspec := xor_range_loop.spec e.data.slice x y count 0#usize hxy hy (by scalar_tac)
  simp [lift]
  apply WP.spec_bind hspec
  rintro s ⟨hs1, hs2⟩
  simp only [WP.spec_ok]
  refine ⟨⟨rfl, rfl, hs1⟩, ?_⟩
  intro k
  have h0 : x.val + (0#usize).val = x.val := by simp
  rw [h0] at hs2
  exact hs2 k

@[step] theorem xor_leaf.spec (e : formal.environment.model.elements.Elements) (base : Std.Usize)
    (h : base.val + 4 ≤ e.data.val.length) :
    Inst.xor_leaf e base ⦃ r => Frame e r ∧ ∀ k, lel r.data.val k =
      if k = base.val
      then lel e.data.val k + lel e.data.val (base.val + 1) + lel e.data.val (base.val + 2)
      else if k = base.val + 1 then lel e.data.val k + lel e.data.val (base.val + 3)
      else if k = base.val + 2 then lel e.data.val k + lel e.data.val (base.val + 3)
      else lel e.data.val k ⦄ := by
  dsimp only
  unfold Commonware_verification_reed_solomonEngineTransformShardXor.xor_leaf
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  step as ⟨i2, hi2⟩
  step as ⟨d, hd⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, back, hi4, hback⟩
  subst hback
  step as ⟨i5, hi5⟩
  step as ⟨x1, back1, hx1, hback1⟩
  subst hback1
  step as ⟨i6, hi6⟩
  step as ⟨x2, back2, hx2, hback2⟩
  subst hback2
  step as ⟨i7, hi7⟩
  refine ⟨⟨rfl, rfl, by simp⟩, ?_⟩
  intro k
  have hl : base.val < e.data.val.length := by omega
  have v5 : w i5.val = lel e.data.val base.val + lel e.data.val (base.val + 1) +
      lel e.data.val (base.val + 2) := by
    rw [hi5, UScalar.val_xor, w_xor, hi3, UScalar.val_xor, w_xor, hi4, hb, hc, lel_getElem,
      lel_getElem, lel_getElem, hi, hi1, add_assoc]
  have v6 : w i6.val = lel e.data.val (base.val + 1) + lel e.data.val (base.val + 3) := by
    rw [hi6, UScalar.val_xor, w_xor, hb, hd, lel_getElem, lel_getElem, hi, hi2]
  have v7 : w i7.val = lel e.data.val (base.val + 2) + lel e.data.val (base.val + 3) := by
    rw [hi7, UScalar.val_xor, w_xor, hc, hd, lel_getElem, lel_getElem, hi1, hi2]
  simp only [alloc.vec.Vec.set_val_eq]
  rw [lel_set _ _ _ _ (by simp; omega), lel_set _ _ _ _ (by simp; omega),
    lel_set _ _ _ _ (by omega), v5, v6, v7, hi, hi1]
  by_cases k0 : k = base.val
  · subst k0
    have e1 : ¬ (base.val = base.val + 2) := by omega
    have e2 : ¬ (base.val = base.val + 1) := by omega
    simp only [e1, e2, ↓reduceIte]
  · by_cases k1 : k = base.val + 1
    · subst k1
      have e1 : ¬ (base.val + 1 = base.val + 2) := by omega
      simp only [e1, k0, ↓reduceIte]
    · by_cases k2 : k = base.val + 2
      · subst k2
        simp only [k0, k1, ↓reduceIte]
      · simp only [k0, k1, k2, ↓reduceIte]

/-- The coefficients `c` after passes `1..=m`, as the shards of `e`. -/
def After (c : Nat → GF) (n m : Nat) (e : formal.environment.model.elements.Elements) : Prop :=
  ∀ k < n, lel e.data.val k = partialDeriv c n m k

/-- One pass, as the XOR of a range that production runs. -/
theorem pass_post (c : Nat → GF) (n m t q x cnt i : Nat) (e r : formal.environment.model.elements.Elements)
    (ht : t < 16) (hi : i = m + 1) (htq : i = 2 ^ t * (2 * q + 1)) (hin : i < n)
    (hx : x = i - 2 ^ t) (hc : cnt = min (2 ^ t) (n - i)) (h : After c n m e)
    (hr : ∀ k, lel r.data.val k = if x ≤ k ∧ k < x + cnt
      then lel e.data.val k + lel e.data.val (k - x + i) else lel e.data.val k) :
    After c n (m + 1) r := by
  intro k hk
  have hp := Nat.two_pow_pos t
  have hsplit : 2 ^ t * (2 * q + 1) = 2 ^ t * (2 * q) + 2 ^ t := by ring
  have hiff : InPass n t q k ↔ (x ≤ k ∧ k < x + cnt) := by
    unfold InPass
    omega
  rw [hr k, partialDeriv_succ c n m t q k ht (by omega)]
  by_cases hin' : InPass n t q k
  · have hx' := hiff.mp hin'
    have e1 : k - x + i = k + 2 ^ t := by omega
    simp only [hin', hx', and_self, ↓reduceIte, e1]
    rw [h k hk, h (k + 2 ^ t) hin'.2.2, partialDeriv_of_le c n m (k + 2 ^ t) (by omega)]
  · have hx' : ¬ (x ≤ k ∧ k < x + cnt) := fun h' => hin' (hiff.mpr h')
    simp only [hin', hx', ↓reduceIte]
    exact h k hk

@[step] theorem derivative_pass.spec (e : formal.environment.model.elements.Elements) (i : Std.Usize) (c : Nat → GF)
    (n m : Nat) (hn : e.data.val.length = n) (hn' : n ≤ 65536) (hi : i.val = m + 1)
    (hin : i.val < n) (h : After c n m e) :
    engine.transform.derivative_pass Inst e i ⦃ r => Frame e r ∧ After c n (m + 1) r ⦄ := by
  unfold engine.transform.derivative_pass
  obtain ⟨t, q, htq⟩ := exists_odd_part i.val (by omega)
  have hp := Nat.two_pow_pos t
  have hle : 2 ^ t ≤ i.val := by
    rw [htq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : t < 16 := by
    by_contra hc
    have : 2 ^ 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨width, hwidth⟩
  have hw : width.val = 2 ^ t := by
    have hnot : (~~~i1).val = 2 ^ System.Platform.numBits - 1 - i1.val := by
      show (~~~i1.bv).toNat = _
      rw [BitVec.toNat_not]
      rfl
    rw [hwidth, UScalar.val_and, hi2, hnot, hi1]
    exact lowest_bit _ i.val t q i.bv.isLt htq
  step as ⟨i3, hi3⟩
  step as ⟨rest, hrest⟩
  split
  · have hlt : width.val < rest.val := by scalar_tac
    step as ⟨i4, hi4⟩
    step as ⟨r, hr1, hr2⟩
    exact ⟨hr1, pass_post c n m t q i4.val width.val i.val e r ht hi htq hin (by omega)
      (by omega) h hr2⟩
  · have hge : ¬ width.val < rest.val := by scalar_tac
    step as ⟨i4, hi4⟩
    step as ⟨r, hr1, hr2⟩
    exact ⟨hr1, pass_post c n m t q i4.val rest.val i.val e r ht hi htq hin (by omega)
      (by omega) h hr2⟩

theorem derivative_blocks_loop.spec (e : formal.environment.model.elements.Elements) (stop base : Std.Usize)
    (c : Nat → GF) (n : Nat) (hn : e.data.val.length = n) (hn' : n ≤ 65536)
    (hstop : stop.val % 4 = 0) (hstop' : stop.val ≤ n) (hbase : base.val % 4 = 0)
    (hle : base.val ≤ stop.val) (h : After c n (base.val - 1) e) :
    engine.transform.derivative_blocks_loop Inst e stop base ⦃ r =>
      Frame e r ∧ After c n (stop.val - 1) r ⦄ := by
  unfold engine.transform.derivative_blocks_loop
  split
  · have hlt : base.val < stop.val := by scalar_tac
    have hpass : (if base != 0#usize then engine.transform.derivative_pass Inst e base
        else Result.ok e) ⦃ r => Frame e r ∧ After c n base.val r ⦄ := by
      split
      · have hne : base.val ≠ 0 := by scalar_tac
        have h1 := derivative_pass.spec e base c n (base.val - 1) hn hn' (by omega) (by omega) h
        rw [show base.val - 1 + 1 = base.val by omega] at h1
        exact h1
      · have h0 : base.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        rw [h0] at h ⊢
        exact ⟨Frame.refl e, h⟩
    apply WP.spec_bind hpass
    rintro e1 ⟨hf1, ha1⟩
    have hlen1 : e1.data.val.length = n := by rw [hf1.2.2, hn]
    step as ⟨e2, hf2, he2⟩
    step as ⟨base1, hbase1⟩
    obtain ⟨j, hj⟩ : ∃ j, base.val = 4 * j := ⟨base.val / 4, by omega⟩
    have ha2 : After c n (base1.val - 1) e2 := by
      intro k hk
      have hc : ∀ d, 1 ≤ d → 4 * j + d < n →
          lel e1.data.val (4 * j + d) = c (4 * j + d) := by
        intro d hd hdn
        rw [ha1 _ hdn, hj, partialDeriv_of_le c n (4 * j) _ (by omega)]
      rw [hbase1, hj, show 4 * j + 4 - 1 = 4 * j + 3 by omega,
        partialDeriv_leaf c n j k (by omega), he2 k, hj, hc 1 (by omega) (by omega),
        hc 2 (by omega) (by omega), hc 3 (by omega) (by omega), ha1 k hk, hj]
    refine WP.spec_mono (derivative_blocks_loop.spec e2 stop base1 c n (by rw [hf2.2.2, hlen1])
      hn' hstop hstop' (by omega) (by omega) ha2) ?_
    rintro r ⟨hr1, hr2⟩
    exact ⟨(hf1.trans hf2).trans hr1, hr2⟩
  · have hge : base.val = stop.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [← hge]
    exact ⟨Frame.refl e, h⟩
termination_by stop.val - base.val
decreasing_by scalar_decr_tac

theorem derivative_passes_loop.spec (e : formal.environment.model.elements.Elements) (stop i : Std.Usize)
    (c : Nat → GF) (n : Nat) (hn : e.data.val.length = n) (hn' : n ≤ 65536)
    (hstop : stop.val = n) (hi : 1 ≤ i.val) (hle : i.val ≤ n ∨ n = 0)
    (h : After c n (i.val - 1) e) :
    engine.transform.derivative_passes_loop Inst e stop i ⦃ r =>
      Frame e r ∧ After c n (n - 1) r ⦄ := by
  unfold engine.transform.derivative_passes_loop
  split
  · have hlt : i.val < n := by scalar_tac
    step as ⟨e1, hf1, ha1⟩
    step as ⟨i1, hi1⟩
    rw [show i.val - 1 + 1 = i1.val - 1 by omega] at ha1
    refine WP.spec_mono (derivative_passes_loop.spec e1 stop i1 c n (by rw [hf1.2.2, hn])
      hn' hstop (by omega) (by omega) ha1) ?_
    rintro r ⟨hr1, hr2⟩
    exact ⟨hf1.trans hr1, hr2⟩
  · have hge : ¬ i.val < n := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨Frame.refl e, ?_⟩
    rcases hle with hle | hle
    · rw [show n - 1 = i.val - 1 by omega]
      exact h
    · intro k hk
      omega
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

/-- The schedule from `start`, a multiple of four, on shards that hold the coefficients after the
passes below `start`: it leaves every coefficient plus its derivative coefficient. -/
theorem formal_derivative.spec_from (e : formal.environment.model.elements.Elements) (start : Std.Usize)
    (c : Nat → GF) (n : Nat) (hn : e.data.val.length = n) (hn' : n ≤ 65536)
    (hstart : start.val % 4 = 0) (hle : start.val ≤ n) (h : After c n (start.val - 1) e) :
    engine.transform.formal_derivative Inst e start ⦃ r =>
      Frame e r ∧ ∀ k < n, lel r.data.val k = c k + derivCoeff c n k ⦄ := by
  unfold engine.transform.formal_derivative
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨fused, hfused⟩
  have hblocks := derivative_blocks_loop.spec e fused start c n hn hn' (by omega) (by omega)
    hstart (by omega) h
  simp only [engine.transform.derivative_blocks]
  apply WP.spec_bind hblocks
  rintro e1 ⟨hf1, ha1⟩
  have hlen1 : e1.data.val.length = n := by rw [hf1.2.2, hn]
  split
  · have h0 : fused.val = 0 := by scalar_tac
    unfold engine.transform.derivative_passes
    step as ⟨stop, hstop⟩
    rw [h0] at ha1
    refine WP.spec_mono (derivative_passes_loop.spec e1 stop 1#usize c n hlen1 hn' (by omega)
      (by simp) (by scalar_tac) ha1) ?_
    rintro r ⟨hr1, hr2⟩
    refine ⟨hf1.trans hr1, ?_⟩
    intro k hk
    rw [hr2 k hk, partialDeriv_last]
  · have h0 : fused.val ≠ 0 := by scalar_tac
    unfold engine.transform.derivative_passes
    step as ⟨stop, hstop⟩
    refine WP.spec_mono (derivative_passes_loop.spec e1 stop fused c n hlen1 hn' (by omega)
      (by omega) (by omega) ha1) ?_
    rintro r ⟨hr1, hr2⟩
    refine ⟨hf1.trans hr1, ?_⟩
    intro k hk
    rw [hr2 k hk, partialDeriv_last]

/-- The coefficients a vector of elements holds. -/
def coeffs (e : formal.environment.model.elements.Elements) (k : Nat) : GF := lel e.data.val k

/-- Production's formal derivative, on at most `2^16` shards of one element each, adds to every
coefficient its coefficient in the derivative. It leaves the tables and the number of shards. -/
@[step] theorem formal_derivative.spec (e : formal.environment.model.elements.Elements)
    (hn : e.data.val.length ≤ 65536) :
    engine.transform.formal_derivative Inst e 0#usize ⦃ r =>
      r.exp = e.exp ∧ r.log = e.log ∧ r.data.val.length = e.data.val.length ∧
      ∀ k < e.data.val.length,
        coeffs r k = coeffs e k + derivCoeff (coeffs e) e.data.val.length k ⦄ := by
  refine WP.spec_mono (formal_derivative.spec_from e 0#usize (coeffs e) e.data.val.length rfl hn
    (by simp) (by simp) ?_) ?_
  · intro k _
    rw [partialDeriv_of_le _ _ _ _ (by simp)]
    rfl
  · rintro r ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- In polynomial terms: the result holds the coefficients of the polynomial plus its
derivative, in the basis of the additive FFT. -/
theorem nov_derivative_add (c d : Nat → GF) (n : Nat)
    (h : ∀ k < n, d k = c k + derivCoeff c n k) :
    nov d n = nov c n + derivative (nov c n) := by
  rw [nov_derivative, ← nov_add]
  exact nov_congr _ _ _ h

/-- At a point the result evaluates to the polynomial plus its derivative. -/
theorem novEval_derivative_add (c d : Nat → GF) (n x : Nat) (hx : x < 65536)
    (h : ∀ k < n, d k = c k + derivCoeff c n k) :
    novEval d n x = eval (w x) (nov c n) + eval (w x) (derivative (nov c n)) := by
  rw [← nov_eval d n x hx, nov_derivative_add c d n h, eval_add]

/-- At a root of the polynomial the result evaluates to the derivative: this is what the
decoder uses, at the erased positions, where the product with the erasure locator vanishes. -/
theorem novEval_derivative_at_root (c d : Nat → GF) (n x : Nat) (hx : x < 65536)
    (h : ∀ k < n, d k = c k + derivCoeff c n k) (hroot : novEval c n x = 0) :
    novEval d n x = novEval (derivCoeff c n) n x := by
  rw [novEval_derivative_add c d n x hx h, nov_eval c n x hx, hroot, zero_add,
    nov_derivative_eval c n x hx]

/-! ## The claim -/

/-- The clear bits from `b` on that the reference has still to add. -/
def restBits (n k b : Nat) : Finset Nat :=
  (range 16).filter (fun j => b ≤ j ∧ k.testBit j = false ∧ k + 2 ^ j < n)

theorem restBits_succ (n k b : Nat) (hb : b < 16) :
    restBits n k b = if k.testBit b = false ∧ k + 2 ^ b < n
      then insert b (restBits n k (b + 1)) else restBits n k (b + 1) := by
  unfold restBits
  ext j
  by_cases hc : k.testBit b = false ∧ k + 2 ^ b < n
  · simp only [hc, and_self, ↓reduceIte, mem_filter, mem_insert, mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hj : j = b
      · exact Or.inl hj
      · exact Or.inr ⟨h1, by omega, h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · subst h; exact ⟨hb, le_refl _, hc⟩
      · exact ⟨h1, by omega, h3⟩
  · simp only [hc, ↓reduceIte, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hj : j ≠ b := by
        rintro rfl
        exact hc h3
      exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩

theorem not_mem_restBits (n k b : Nat) : b ∉ restBits n k (b + 1) := by
  unfold restBits
  rw [mem_filter]
  rintro ⟨_, h, _⟩
  omega

theorem derivative_coefficient_loop.spec (data : Slice Std.U16) (k : Std.Usize)
    (value : Std.U16) (b : Std.Usize) (hk : k.val < data.val.length)
    (hlen : data.val.length ≤ 65536) (hb : b.val ≤ 16) :
    formal.environment.model.reference.derivative_coefficient_loop data k value b ⦃ r =>
      w r.val = w value.val +
        ∑ j ∈ restBits data.val.length k.val b.val, lel data.val (k.val + 2 ^ j) ⦄ := by
  unfold formal.environment.model.reference.derivative_coefficient_loop
  simp only [engine.field.GF_BITS]
  have hsize := usize_size_ge
  have hnb := numBits_ge
  split
  · have hlt : b.val < 16 := by scalar_tac
    have hpow : 2 ^ b.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.reducePow] at hpow
    have hshl : 1 <<< b.val % Usize.size = 2 ^ b.val := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨i, hi⟩
    rw [hshl] at hi
    step as ⟨index, hindex⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have h2 : i2.val = k.val / 2 ^ b.val % 2 := by
      rw [hi2, UScalar.val_and, hi1, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    have hbit : k.val.testBit b.val = false ↔ i2.val = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, h2]
      omega
    rw [restBits_succ _ _ _ hlt]
    split
    · have hz : i2.val = 0 := by scalar_tac
      simp only [Slice.len]
      split
      · have hin : index.val < data.val.length := by scalar_tac
        step as ⟨i4, hi4⟩
        step as ⟨b1, hb1⟩
        refine WP.spec_mono (derivative_coefficient_loop.spec data k (value ^^^ i4) b1 hk hlen
          (by omega)) ?_
        intro r hr
        have hc : k.val.testBit b.val = false ∧ k.val + 2 ^ b.val < data.val.length :=
          ⟨hbit.mpr hz, by omega⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [sum_insert (not_mem_restBits _ _ _), hr, UScalar.val_xor, w_xor, hi4,
          lel_getElem, hindex, hi, hb1, add_assoc]
      · have hin : ¬ index.val < data.val.length := by scalar_tac
        step as ⟨b1, hb1⟩
        refine WP.spec_mono (derivative_coefficient_loop.spec data k value b1 hk hlen
          (by omega)) ?_
        intro r hr
        have hc : ¬ (k.val.testBit b.val = false ∧ k.val + 2 ^ b.val < data.val.length) := by
          rintro ⟨_, h⟩
          omega
        simp only [hc, ↓reduceIte]
        rw [hr, hb1]
    · have hz : ¬ i2.val = 0 := by scalar_tac
      step as ⟨b1, hb1⟩
      refine WP.spec_mono (derivative_coefficient_loop.spec data k value b1 hk hlen
        (by omega)) ?_
      intro r hr
      have hc : ¬ (k.val.testBit b.val = false ∧ k.val + 2 ^ b.val < data.val.length) := by
        rintro ⟨h, _⟩
        exact hz (hbit.mp h)
      simp only [hc, ↓reduceIte]
      rw [hr, hb1]
  · have hge : b.val = 16 := by scalar_tac
    simp only [WP.spec_ok]
    have hempty : restBits data.val.length k.val b.val = ∅ := by
      unfold restBits
      apply filter_false_of_mem
      intro j hj
      rw [mem_range] at hj
      omega
    rw [hempty, sum_empty, add_zero]
termination_by 16 - b.val
decreasing_by all_goals scalar_decr_tac

/-- The reference is the coefficient plus its coefficient in the derivative. -/
@[step] theorem derivative_coefficient.spec (data : Slice Std.U16) (k : Std.Usize)
    (hk : k.val < data.val.length) (hlen : data.val.length ≤ 65536) :
    formal.environment.model.reference.derivative_coefficient data k ⦃ r =>
      w r.val = lel data.val k.val + derivCoeff (lel data.val) data.val.length k.val ⦄ := by
  unfold formal.environment.model.reference.derivative_coefficient
  step as ⟨value, hvalue⟩
  refine WP.spec_mono (derivative_coefficient_loop.spec data k value 0#usize hk hlen
    (by simp)) ?_
  intro r hr
  rw [hr, hvalue, lel_getElem]
  congr 1

/-- Claim `formal_derivative_is_coefficientwise`. -/
theorem formal_derivative_is_coefficientwise_true (input : formal.claims.inputs.FormalDerivativeIsCoefficientwise) :
    formal.claims.formal_derivative_is_coefficientwise input = RustM.ok true := by
  obtain ⟨data, k⟩ := input
  apply ok_true
  unfold formal.claims.formal_derivative_is_coefficientwise
  simp only [clone.bind_vec_clone_u16]
  simp only [engine.field.GF_ORDER]
  split
  · step*
  split
  · step*
  have hlen : data.val.length ≤ 65536 := by scalar_tac
  have hk : k.val < data.val.length := by scalar_tac
  step as ⟨tables, ht⟩
  simp only [alloc.vec.Vec.deref]
  step as ⟨expected, hexpected⟩
  step as ⟨e, he1, he2, he3, he4⟩
  step as ⟨i2, hi2⟩
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  apply w_inj _ _ (by scalar_tac) (by scalar_tac)
  have h4 := he4 k.val hk
  simp only [coeffs] at h4
  rw [hi2, lel_getElem, h4, hexpected]
  simp only [Slice.from_val]
  rfl

end
end
end commonware_verification_reed_solomon.derivative
