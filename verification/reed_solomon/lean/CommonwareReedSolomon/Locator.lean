module
public import CommonwareReedSolomon.Walsh
public import Mathlib.Data.ZMod.Basic

/-! # Arithmetic modulo `GF_MODULUS` and the convolution with a logarithm table

Logarithms are counted modulo 65535, in a `u16` where 0 and 65535 both stand for zero. This file
relates that arithmetic to `ZMod 65535` and proves that transforming an erasure indicator,
multiplying by a scaled transform of a table `L` and transforming again gives, at position `i`,
the sum of `L (i ^^^ j)` over the erased `j` other than `i`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.locator
open Finset commonware_verification_reed_solomon.walsh
@[expose] public section

/-- The integers modulo `GF_MODULUS`. -/
abbrev Z := ZMod 65535

/-! ## Numbers as residues -/

/-- Two numbers are the same residue when they are congruent modulo 65535. -/
theorem cast_eq_iff (a b : Nat) : (a : Z) = (b : Z) ↔ a % 65535 = b % 65535 :=
  ZMod.natCast_eq_natCast_iff' a b 65535

theorem cast_modulus : ((65535 : Nat) : Z) = 0 := by decide

/-- `GF_ORDER` is one modulo `GF_MODULUS`. -/
theorem two_pow_sixteen : (2 : Z) ^ 16 = 1 := by decide

/-- `2^(16-k)` is the inverse of `2^k`. -/
theorem two_pow_mul (k : Nat) (hk : k ≤ 16) : (2 : Z) ^ (16 - k) * 2 ^ k = 1 := by
  rw [← pow_add, Nat.sub_add_cancel hk, two_pow_sixteen]

/-- What `add_mod` returns is the sum. -/
theorem add_cast (r x y : Nat) (h : r % 65535 = (x + y) % 65535) : (r : Z) = x + y := by
  rw [← Nat.cast_add]
  exact (cast_eq_iff _ _).2 h

/-- What `sub_mod` returns is the difference. -/
theorem sub_cast (r x y : Nat) (h : (r + y) % 65535 = x % 65535) : (r : Z) = x - y := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add]
  exact (cast_eq_iff _ _).2 h

/-- `GF_MODULUS - v` is the negation. -/
theorem neg_cast (v : Nat) (hv : v ≤ 65535) : ((65535 - v : Nat) : Z) = -(v : Z) := by
  rw [Nat.cast_sub hv, cast_modulus, zero_sub]

/-- Adding the two 16-bit halves of a number reduces it modulo 65535. -/
theorem halves_mod (p : Nat) : (p % 65536 + p / 65536) % 65535 = p % 65535 := by omega

theorem mul_high_lt (x y : Nat) (hx : x < 65536) (hy : y < 65536) : x * y / 65536 < 65536 := by
  have : x * y < 65536 * 65536 := Nat.mul_lt_mul'' hx hy
  omega

/-- What `mul_mod` returns is the product: it adds, with `add_mod`, the halves of the 32-bit
product. -/
theorem mul_cast (r x y : Nat) (h : r % 65535 = (x * y % 65536 + x * y / 65536) % 65535) :
    (r : Z) = x * y := by
  rw [← Nat.cast_mul]
  exact (cast_eq_iff _ _).2 (by rw [h, halves_mod])

/-! ## Rotation -/

/-- A 16-bit number rotated right by `s` places. -/
def rot (v s : Nat) : Nat := v / 2 ^ s + v % 2 ^ s * 2 ^ (16 - s)

theorem rot_parts (v s : Nat) (hs : s ≤ 16) (hv : v < 65536) :
    v / 2 ^ s < 2 ^ (16 - s) ∧ v % 2 ^ s * 2 ^ (16 - s) + 2 ^ (16 - s) ≤ 65536 := by
  have e : 2 ^ (16 - s) * 2 ^ s = 65536 := by
    rw [← pow_add, Nat.sub_add_cancel hs]; rfl
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), e]
    exact hv
  · have h1 : v % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have h2 := Nat.mul_le_mul_right (2 ^ (16 - s)) h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ s), e] at h2
    exact h2

theorem rot_lt (v s : Nat) (hs : s ≤ 16) (hv : v < 65536) : rot v s < 65536 := by
  have := rot_parts v s hs hv
  unfold rot
  omega

/-- The rotation as shifts joined by OR. -/
theorem rot_eq_or (v s : Nat) (hs : s ≤ 16) (hv : v < 65536) :
    v >>> s ||| (v <<< (16 - s)) % 65536 = rot v s := by
  have e : 2 ^ s * 2 ^ (16 - s) = 2 ^ 16 := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have h := rot_parts v s hs hv
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show 65536 = 2 ^ 16 from rfl, ← e,
    Nat.mul_mod_mul_right, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h.1]
  unfold rot
  rw [Nat.add_comm, Nat.mul_comm]

/-- The rotation as the sum that `BitVec.toNat_rotateRight_eq_add` gives. -/
theorem rot_eq_add (v s : Nat) (hs : s ≤ 16) (hv : v < 65536) :
    (v / 2 ^ s + v * 2 ^ (16 - s)) % 65536 = rot v s := by
  have e : 2 ^ s * 2 ^ (16 - s) = 65536 := by
    rw [← pow_add, Nat.add_sub_cancel' hs]; rfl
  have hl := rot_lt v s hs hv
  unfold rot at hl ⊢
  have h1 : v * 2 ^ (16 - s) = 65536 * (v / 2 ^ s) + v % 2 ^ s * 2 ^ (16 - s) := by
    conv_lhs => rw [← Nat.div_add_mod v (2 ^ s)]
    rw [Nat.add_mul, ← e]
    ring
  rw [h1]
  omega

/-- Rotating right by `s` places multiplies by `2^(16-s)` modulo 65535. -/
theorem rot_mod (v s : Nat) (hs : s ≤ 16) : rot v s % 65535 = v * 2 ^ (16 - s) % 65535 := by
  have e : 2 ^ s * 2 ^ (16 - s) = 65536 := by
    rw [← pow_add, Nat.add_sub_cancel' hs]; rfl
  have h1 : v * 2 ^ (16 - s) = 65536 * (v / 2 ^ s) + v % 2 ^ s * 2 ^ (16 - s) := by
    conv_lhs => rw [← Nat.div_add_mod v (2 ^ s)]
    rw [Nat.add_mul, ← e]
    ring
  unfold rot
  rw [h1]
  omega

/-- Rotating right by `s` places divides by `2^s`. -/
theorem rot_cast (v s : Nat) (hs : s ≤ 16) : (rot v s : Z) = 2 ^ (16 - s) * (v : Z) := by
  have h := (cast_eq_iff _ _).2 (rot_mod v s hs)
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- `rotate_right` on a `u16` divides by `2^s` modulo 65535. -/
theorem rotateRight_cast (x : BitVec 16) (s : Nat) (hs : s < 16) :
    ((x.rotateRight s).toNat : Z) = 2 ^ (16 - s) * (x.toNat : Z) := by
  rw [BitVec.toNat_rotateRight_eq_add, Nat.mod_eq_of_lt hs, show 2 ^ 16 = 65536 from rfl,
    rot_eq_add _ s (by omega) x.isLt, rot_cast _ s (by omega)]

/-! ## The convolution -/

/-- On 65536 points the transform is its own inverse modulo 65535. -/
theorem wht_wht_sixteen (a : Nat → Z) (i : Nat) (hi : i < 65536) :
    wht 16 (wht 16 a) i = a i := by
  rw [wht_wht 16 a i hi, two_pow_sixteen, one_mul]

/-- On `2^k` points the transform scaled by `2^(16-k)` inverts the transform modulo 65535. -/
theorem wht_wht_scaled (k : Nat) (hk : k ≤ 16) (a : Nat → Z) (i : Nat) (hi : i < 2 ^ k) :
    wht k (fun j => 2 ^ (16 - k) * wht k a j) i = a i := by
  rw [wht_smul, wht_wht k a i hi, ← mul_assoc, two_pow_mul k hk, one_mul]

variable {R : Type} [CommRing R]

/-- What `convolve` computes on `2^k` entries: the transform that skips the blocks starting at or
after `m`, the product with the kernel `K`, and the full transform. -/
def convolve (k m : Nat) (K e : Nat → R) : Nat → R :=
  fwhtFrom (2 ^ k) k 0 (fun j => fwhtFrom m k 0 e j * K j)

/-- With the transform of `L` scaled by the inverse of `2^k` as kernel, `convolve` is the
XOR-convolution of the data with `L`, when the data are zero from `m` on. -/
theorem convolve_eq (k m : Nat) (c : R) (hc : c * 2 ^ k = 1) (L K e : Nat → R)
    (hK : ∀ j < 2 ^ k, K j = c * wht k L j) (he : ∀ j, m ≤ j → j < 2 ^ k → e j = 0)
    (i : Nat) (hi : i < 2 ^ k) :
    convolve k m K e i = ∑ j ∈ range (2 ^ k), e j * L (i ^^^ j) := by
  unfold convolve
  rw [fwhtFrom_eq_wht' k (2 ^ k) _ (fun j h1 h2 => absurd h2 (by omega)) i hi]
  have h1 : ∀ j < 2 ^ k, fwhtFrom m k 0 e j * K j = c * (wht k e j * wht k L j) := by
    intro j hj
    rw [fwhtFrom_eq_wht' k m e he j hj, hK j hj]
    ring
  rw [wht_congr k _ _ h1, wht_smul, wht_mul_wht k e L i hi, ← mul_assoc, hc, one_mul]

/-- The sum over the erased positions other than `i`, from the convolution with an indicator. -/
theorem sum_indicator (k : Nat) (L : Nat → R) (hL : L 0 = 0) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 2 ^ k) (e : Nat → R) (he : ∀ j < 2 ^ k, e j = if j ∈ E then 1 else 0)
    (i : Nat) :
    ∑ j ∈ range (2 ^ k), e j * L (i ^^^ j) = ∑ j ∈ E.erase i, L (i ^^^ j) := by
  have h1 : ∀ j ∈ range (2 ^ k), e j * L (i ^^^ j) = if j ∈ E then L (i ^^^ j) else 0 := by
    intro j hj
    rw [he j (mem_range.1 hj)]
    split <;> simp
  have h2 : (range (2 ^ k)).filter (fun j => j ∈ E) = E := by
    ext j
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hE j h, h⟩⟩
  rw [sum_congr rfl h1, ← sum_filter, h2, sum_erase]
  rw [Nat.xor_self, hL]

/-- The logarithm of the erasure locator, as the pipeline computes it on `2^k` entries: for an
indicator `e` of the erased positions `E`, all below `m`, and the kernel `2^(16-k)` times the
transform of `L`, entry `i` is the sum of `L (i ^^^ j)` over the erased `j` other than `i`. -/
theorem convolve_indicator (k m : Nat) (hk : k ≤ 16) (L K e : Nat → Z) (hL : L 0 = 0)
    (hK : ∀ j < 2 ^ k, K j = 2 ^ (16 - k) * wht k L j) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < m ∧ j < 2 ^ k) (he : ∀ j < 2 ^ k, e j = if j ∈ E then 1 else 0)
    (i : Nat) (hi : i < 2 ^ k) :
    convolve k m K e i = ∑ j ∈ E.erase i, L (i ^^^ j) := by
  rw [convolve_eq k m _ (two_pow_mul k hk) L K e hK _ i hi,
    sum_indicator k L hL E (fun j hj => (hE j hj).2) e he]
  intro j hm hj
  rw [he j hj]
  have : j ∉ E := fun h => absurd (hE j h).1 (by omega)
  simp [this]

/-- The full-size case: the kernel is the transform of `L` itself. -/
theorem convolve_indicator_full (m : Nat) (L K e : Nat → Z) (hL : L 0 = 0)
    (hK : ∀ j < 65536, K j = wht 16 L j) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < m ∧ j < 65536) (he : ∀ j < 65536, e j = if j ∈ E then 1 else 0)
    (i : Nat) (hi : i < 65536) :
    convolve 16 m K e i = ∑ j ∈ E.erase i, L (i ^^^ j) :=
  convolve_indicator 16 m (by decide) L K e hL (fun j hj => by rw [hK j hj]; simp) E hE he i hi

end
end commonware_verification_reed_solomon.locator
