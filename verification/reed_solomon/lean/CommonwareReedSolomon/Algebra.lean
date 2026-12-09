module
public import CommonwareReedSolomon.Field

/-! # The field on Cantor coordinates

An element of GF(2^16) is a number below 65536: its coordinates in the Cantor basis. Addition is
XOR and `gmul` is the product. This file proves the field laws for `gmul` and relates it to
production's `mul`, which takes the logarithm of its multiplier. Checked; nothing here is
trusted. -/

namespace commonware_verification_reed_solomon.algebra
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
@[expose] public section

/-! ## Polynomials modulo `GF_POLYNOMIAL` -/

theorem pmul_comm (p q : Nat) (hp : p < 65536) (hq : q < 65536) : pmul p q = pmul q p := by
  by_cases h0 : p = 0
  · subst h0; rw [pmul_zero_left, pmul_zero_right]
  by_cases h1 : q = 0
  · subst h1; rw [pmul_zero_left, pmul_zero_right]
  obtain ⟨i, _, rfl⟩ := pw_surj p h0 hp
  obtain ⟨j, _, rfl⟩ := pw_surj q h1 hq
  rw [pmul_pw_pw, pmul_pw_pw, Nat.add_comm]

theorem pmul_assoc (p q r : Nat) (hp : p < 65536) (hq : q < 65536) (hr : r < 65536) :
    pmul (pmul p q) r = pmul p (pmul q r) := by
  by_cases h0 : p = 0
  · subst h0; simp only [pmul_zero_left]
  by_cases h1 : q = 0
  · subst h1; simp only [pmul_zero_left, pmul_zero_right]
  by_cases h2 : r = 0
  · subst h2; simp only [pmul_zero_right]
  obtain ⟨i, _, rfl⟩ := pw_surj p h0 hp
  obtain ⟨j, _, rfl⟩ := pw_surj q h1 hq
  obtain ⟨k, _, rfl⟩ := pw_surj r h2 hr
  rw [pmul_pw_pw, pmul_pw_pw, pmul_pw_pw, pmul_pw_pw, Nat.add_assoc]

theorem pmul_eq_zero (p q : Nat) (hp : p < 65536) (hq : q < 65536) (h : pmul p q = 0) :
    p = 0 ∨ q = 0 := by
  by_cases h0 : p = 0
  · exact Or.inl h0
  by_cases h1 : q = 0
  · exact Or.inr h1
  obtain ⟨i, _, rfl⟩ := pw_surj p h0 hp
  obtain ⟨j, _, rfl⟩ := pw_surj q h1 hq
  rw [pmul_pw_pw] at h
  exact absurd h (pw_ne_zero _)

theorem ofPoly_one : ofPoly 1 = 1 := by
  have := ofPoly_toPoly 1 (by decide)
  rwa [toPoly_one] at this

theorem toPoly_eq_zero (a : Nat) (ha : a < 65536) (h : toPoly a = 0) : a = 0 :=
  toPoly_inj a 0 ha (by decide) (by rw [h, toPoly_zero])

/-! ## The product of two elements -/

/-- The product of the elements `a` and `b`, in Cantor coordinates. -/
def gmul (a b : Nat) : Nat := ofPoly (pmul (toPoly a) (toPoly b))

theorem gmul_lt (a b : Nat) : gmul a b < 65536 := ofPoly_lt _

theorem toPoly_gmul (a b : Nat) : toPoly (gmul a b) = pmul (toPoly a) (toPoly b) :=
  toPoly_ofPoly _ (pmul_lt _ _ (toPoly_lt a))

theorem gmul_comm (a b : Nat) : gmul a b = gmul b a := by
  unfold gmul
  rw [pmul_comm _ _ (toPoly_lt a) (toPoly_lt b)]

theorem gmul_assoc (a b c : Nat) : gmul (gmul a b) c = gmul a (gmul b c) := by
  apply toPoly_inj _ _ (gmul_lt _ _) (gmul_lt _ _)
  rw [toPoly_gmul, toPoly_gmul, toPoly_gmul, toPoly_gmul,
    pmul_assoc _ _ _ (toPoly_lt a) (toPoly_lt b) (toPoly_lt c)]

theorem gmul_xor_left (a b c : Nat) : gmul (a ^^^ b) c = gmul a c ^^^ gmul b c := by
  unfold gmul
  rw [toPoly_xor, pmul_xor_left, ofPoly_xor]

theorem gmul_xor_right (a b c : Nat) : gmul a (b ^^^ c) = gmul a b ^^^ gmul a c := by
  unfold gmul
  rw [toPoly_xor, pmul_xor_right, ofPoly_xor]

theorem gmul_zero_left (b : Nat) : gmul 0 b = 0 := by
  unfold gmul
  rw [toPoly_zero, pmul_zero_left, ofPoly_zero]

theorem gmul_zero_right (a : Nat) : gmul a 0 = 0 := by
  unfold gmul
  rw [toPoly_zero, pmul_zero_right, ofPoly_zero]

theorem gmul_one (a : Nat) (ha : a < 65536) : gmul a 1 = a := by
  unfold gmul
  rw [toPoly_one, pmul_one, ofPoly_toPoly a ha]

theorem one_gmul (a : Nat) (ha : a < 65536) : gmul 1 a = a := by
  rw [gmul_comm, gmul_one a ha]

/-- There are no zero divisors. -/
theorem gmul_eq_zero (a b : Nat) (ha : a < 65536) (hb : b < 65536) (h : gmul a b = 0) :
    a = 0 ∨ b = 0 := by
  have h1 : pmul (toPoly a) (toPoly b) = 0 := by rw [← toPoly_gmul, h, toPoly_zero]
  rcases pmul_eq_zero _ _ (toPoly_lt a) (toPoly_lt b) h1 with h2 | h2
  · exact Or.inl (toPoly_eq_zero a ha h2)
  · exact Or.inr (toPoly_eq_zero b hb h2)

/-- Every element but zero has an inverse. -/
theorem exists_inverse (a : Nat) (h0 : a ≠ 0) (ha : a < 65536) : ∃ b < 65536, gmul a b = 1 := by
  have hne : toPoly a ≠ 0 := fun e => h0 (toPoly_eq_zero a ha e)
  obtain ⟨j, hj, e⟩ := pw_surj (toPoly a) hne (toPoly_lt a)
  refine ⟨ofPoly (pw (65535 - j)), ofPoly_lt _, ?_⟩
  unfold gmul
  rw [toPoly_ofPoly _ (pw_lt _), ← e, pmul_pw_pw, show j + (65535 - j) = 65535 by omega,
    pw_modulus, ofPoly_one]

/-- Squaring is additive: the field has characteristic two. -/
theorem gmul_self_xor (a b : Nat) :
    gmul (a ^^^ b) (a ^^^ b) = gmul a a ^^^ gmul b b := by
  rw [gmul_xor_left, gmul_xor_right, gmul_xor_right, gmul_comm b a, Nat.xor_assoc, xor_cancel]

/-! ## Logarithms -/

/-- The element with logarithm `n`: `x^n` in Cantor coordinates. -/
def gexp (n : Nat) : Nat := ofPoly (pw n)

theorem gexp_lt (n : Nat) : gexp n < 65536 := ofPoly_lt _

/-- Production's `mul` multiplies by the element whose logarithm it is given. -/
theorem fmul_eq_gmul (a n : Nat) : fmul a n = gmul a (gexp n) := by
  unfold fmul gmul gexp
  rw [toPoly_ofPoly _ (pw_lt n), pmul_pw _ _ (toPoly_lt a)]

theorem exp_eq_gexp (exp log : Table) (h : TableSpec exp log) (n : Nat) (hn : n < 65536) :
    get exp n = gexp n := by
  unfold gexp
  rw [← h.exp_pw n hn, ofPoly_toPoly _ (get_lt _ _)]

theorem gexp_log (exp log : Table) (h : TableSpec exp log) (b : Nat) (hb0 : b ≠ 0)
    (hb : b < 65536) : gexp (get log b) = b := by
  unfold gexp
  rw [h.log_pw b hb0 hb, ofPoly_toPoly b hb]

/-- Multiplying through the logarithm of `b` multiplies by `b`. -/
theorem fmul_log (exp log : Table) (h : TableSpec exp log) (a b : Nat) (hb0 : b ≠ 0)
    (hb : b < 65536) : fmul a (get log b) = gmul a b := by
  rw [fmul_eq_gmul, gexp_log exp log h b hb0 hb]

/-- Logarithms count modulo `GF_MODULUS`. -/
theorem fmul_congr (a m n : Nat) (h : m % 65535 = n % 65535) : fmul a m = fmul a n := by
  unfold fmul
  rw [tx_iter_congr _ m n (toPoly_lt a) h]

theorem log_one (exp log : Table) (h : TableSpec exp log) : get log 1 = 0 := by
  apply pw_inj _ _ (h.log_lt 1 (by decide) (by decide)) (by decide)
  rw [h.log_pw 1 (by decide) (by decide), toPoly_one]
  rfl

/-- `mul`, stated with `gmul`. -/
theorem mul.gspec (x log_m : Std.U16) (exp log : Table) (h : TableSpec exp log) :
    engine.field.mul x log_m exp log ⦃ r => r.val = gmul x.val (gexp log_m.val) ⦄ := by
  have e : ∀ r : Std.U16,
      (r.val = gmul x.val (gexp log_m.val)) = (r.val = fmul x.val log_m.val) :=
    fun r => by rw [fmul_eq_gmul]
  simp only [e]
  exact mul.spec x log_m exp log h

/-- The reference `product` is `gmul`. -/
@[step] theorem product.spec (a b : Std.U16) (exp log : Table) (h : TableSpec exp log) :
    formal.environment.model.reference.product a b exp log ⦃ r => r.val = gmul a.val b.val ⦄ := by
  unfold formal.environment.model.reference.product
  step*
  · have hb : b = 0#u16 := by assumption
    subst hb
    simp [gmul_zero_right]
  · have hb : ¬ b = 0#u16 := by assumption
    have hb0 : b.val ≠ 0 := fun e => hb (UScalar.eq_of_val_eq (by simpa using e))
    have h1 : i1.val = get log b.val := by
      rw [i1_post, get_index _ _ (by scalar_tac), i_post, U16.cast_Usize_val_eq]
    rw [r_post, h1, fmul_log exp log h _ _ hb0 (u16_lt b)]

/-! ## The Cantor basis -/

theorem cantor_step : ∀ k < 16, gmul (2 ^ k) (2 ^ k) ^^^ 2 ^ k = 2 ^ k >>> 1 := by
  decide +kernel

/-- In Cantor coordinates the map `y^2 + y` is a shift by one place. -/
theorem gmul_self_xor_self (y : Nat) (hy : y < 65536) : gmul y y ^^^ y = y >>> 1 := by
  apply lin_ext (fun y => gmul y y ^^^ y) (fun y => y >>> 1) _ _ 16 cantor_step y hy
  · intro a b
    simp only [gmul_self_xor]
    simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm]
  · intro a b
    exact Nat.shiftRight_xor_distrib

theorem gmul_xor_one (y : Nat) (hy : y < 65536) : gmul y (y ^^^ 1) = y >>> 1 := by
  rw [gmul_xor_right, gmul_one y hy, gmul_self_xor_self y hy]

/-! ## Products of many elements -/

/-- The product of `f 0, ..., f (n - 1)`. -/
def gprod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => gmul (gprod f n) (f n)

theorem gprod_lt (f : Nat → Nat) (n : Nat) : gprod f n < 65536 := by
  cases n with
  | zero => show 1 < 65536; decide
  | succ n => exact gmul_lt _ _

theorem gprod_congr (f g : Nat → Nat) (n : Nat) (h : ∀ u < n, f u = g u) :
    gprod f n = gprod g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gprod, gprod, ih (fun u hu => h u (by omega)), h n (by omega)]

theorem gprod_add (f : Nat → Nat) (a b : Nat) :
    gprod f (a + b) = gmul (gprod f a) (gprod (fun u => f (a + u)) b) := by
  induction b with
  | zero => rw [gprod, Nat.add_zero, gmul_one _ (gprod_lt f a)]
  | succ b ih => rw [← Nat.add_assoc, gprod, ih, gprod, gmul_assoc]

end
end commonware_verification_reed_solomon.algebra
