module
public import Aeneas
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Polynomials over GF(2) as natural numbers

Bit `i` of a number is the coefficient of `x^i`. `tx` multiplies by `x` modulo
`x^16 + x^5 + x^3 + x^2 + 1` (`GF_POLYNOMIAL`), `xsum t b n` is the XOR of `t i` over the set bits
`i < n` of `b`, and `pmul` is the product of two polynomials. Checked; nothing here is
trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

namespace commonware_verification_reed_solomon.bits

theorem xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Multiplication by `x` modulo `GF_POLYNOMIAL`. -/
def tx (s : Nat) : Nat := ((2 * s) % 65536) ^^^ (if s.testBit 15 then 45 else 0)

theorem tx_lt (s : Nat) : tx s < 65536 := by
  unfold tx
  apply Nat.xor_lt_two_pow (n := 16)
  · omega
  · split <;> decide

theorem tx_zero : tx 0 = 0 := by decide

theorem tx_xor (a b : Nat) : tx (a ^^^ b) = tx a ^^^ tx b := by
  unfold tx
  have h : 2 * (a ^^^ b) = (2 * a) ^^^ (2 * b) := by
    have := Nat.shiftLeft_xor_distrib (a := a) (b := b) (i := 1)
    simpa [Nat.shiftLeft_eq, Nat.mul_comm] using this
  rw [h, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.xor_mod_two_pow, Nat.testBit_xor]
  cases a.testBit 15 <;> cases b.testBit 15 <;> simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm, xor_cancel]

/-- `tx` as Rust computes it: shift, then XOR `GF_POLYNOMIAL` if bit 16 is set. -/
theorem tx_rust (s : Nat) (hs : s < 65536) :
    tx s = if 2 * s ≥ 65536 then (2 * s) ^^^ 65581 else 2 * s := by
  unfold tx
  have hbit : s.testBit 15 = decide (2 * s ≥ 65536) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  rw [hbit]
  by_cases h : 2 * s ≥ 65536
  · simp only [h, decide_true, ite_true]
    have hmod : (2 * s ^^^ 65581) % 2 ^ 16 = 2 * s % 2 ^ 16 ^^^ 65581 % 2 ^ 16 :=
      Nat.xor_mod_two_pow
    have hlt : 2 * s ^^^ 65581 < 2 ^ 16 := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor]
      by_cases h16 : i = 16
      · subst h16
        have : (2 * s).testBit 16 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          simp only [decide_eq_true_eq]
          omega
        rw [this]; decide
      · have h1 : 2 * s < 2 ^ i :=
          Nat.lt_of_lt_of_le (show 2 * s < 2 ^ 17 by omega)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 65581 < 2 ^ i :=
          Nat.lt_of_lt_of_le (show 65581 < 2 ^ 17 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]; rfl
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [hmod]; rfl
  · simp only [h, decide_false, ite_false]
    simp only [Bool.false_eq_true, ite_false, Nat.xor_zero]
    omega

theorem tx_iter_xor (n a b : Nat) : tx^[n] (a ^^^ b) = tx^[n] a ^^^ tx^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ, Function.comp_apply, tx_xor, ih]

theorem tx_iter_zero (n : Nat) : tx^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ, Function.comp_apply, tx_zero, ih]

theorem tx_iter_lt (n a : Nat) (h : a < 65536) : tx^[n] a < 65536 := by
  cases n with
  | zero => simpa using h
  | succ n => rw [Function.iterate_succ_apply']; exact tx_lt _

/-- The XOR of `t i` over the set bits `i < n` of `b`. -/
def xsum (t : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => xsum t b n ^^^ (if b.testBit n then t n else 0)

theorem xsum_xor (t : Nat → Nat) (u v n : Nat) :
    xsum t (u ^^^ v) n = xsum t u n ^^^ xsum t v n := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    simp only [xsum, ih, Nat.testBit_xor]
    cases u.testBit n <;> cases v.testBit n <;>
      simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm, xor_cancel]

theorem xsum_fun_xor (t t' : Nat → Nat) (b n : Nat) :
    xsum (fun i => t i ^^^ t' i) b n = xsum t b n ^^^ xsum t' b n := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    simp only [xsum, ih]
    cases b.testBit n <;> simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm, xor_cancel]

theorem xsum_zero (t : Nat → Nat) (n : Nat) : xsum t 0 n = 0 := by
  induction n with
  | zero => simp [xsum]
  | succ n ih => simp [xsum, ih]

theorem xsum_lt (t : Nat → Nat) (ht : ∀ i, t i < 65536) (b n : Nat) : xsum t b n < 65536 := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    simp only [xsum]
    apply Nat.xor_lt_two_pow (n := 16) ih
    split
    · exact ht n
    · decide

/-- Only the bits below `n` matter. -/
theorem xsum_congr (t : Nat → Nat) (b b' n : Nat) (h : ∀ i < n, b.testBit i = b'.testBit i) :
    xsum t b n = xsum t b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xsum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xsum_mod (t : Nat → Nat) (b n k : Nat) (h : n ≤ k) :
    xsum t (b % 2 ^ k) n = xsum t b n := by
  apply xsum_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow]
  omega

/-- A number below `2^i` has no bits from `i` on. -/
theorem xsum_of_lt (t : Nat → Nat) (b i n : Nat) (hb : b < 2 ^ i) (h : i ≤ n) :
    xsum t b n = xsum t b i := by
  induction n with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ n ih =>
    by_cases hn : i = n + 1
    · subst hn; rfl
    · have hlt : b < 2 ^ n := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [xsum, Nat.testBit_lt_two_pow hlt]
      simpa using ih (by omega)

theorem xsum_two_pow (t : Nat → Nat) (k n : Nat) (h : k < n) : xsum t (2 ^ k) n = t k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xsum]
    by_cases hk : k = n
    · subst hk
      have : xsum t (2 ^ k) k = 0 := by
        rw [← xsum_zero t k]
        apply xsum_congr
        intro i hi
        simp [Nat.testBit_two_pow]; omega
      simp [this, Nat.testBit_two_pow_self]
    · rw [ih (by omega)]
      simp [hk]

theorem xsum_add_two_pow (t : Nat → Nat) (j i : Nat) (hj : j < 2 ^ i) :
    xsum t (j + 2 ^ i) (i + 1) = xsum t j i ^^^ t i := by
  simp only [xsum]
  have h1 : (j + 2 ^ i).testBit i = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl
  rw [h1]
  simp only [ite_true]
  congr 1
  apply xsum_congr
  intro k hk
  rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hk]

/-- A number below `2^(n+1)` is its low `n` bits XOR its bit `n`. -/
theorem split_top (a n : Nat) (h : a < 2 ^ (n + 1)) :
    a = (a % 2 ^ n) ^^^ (if a.testBit n then 2 ^ n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · have hne : n ≠ i := by omega
    by_cases hb : a.testBit n = true <;> simp [hb, hi, hne]
  · by_cases hin : i = n
    · subst hin
      cases hb : a.testBit i <;> simp [Nat.testBit_two_pow_self]
    · have : a < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow this]
      have hne : n ≠ i := by omega
      by_cases hb : a.testBit n = true <;> simp [hb, hi, hne]

/-- Two XOR-linear maps that agree on the powers of two below `2^n` agree below `2^n`. -/
theorem lin_ext (g h : Nat → Nat) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hh : ∀ a b, h (a ^^^ b) = h a ^^^ h b) (n : Nat) (hb : ∀ k < n, g (2 ^ k) = h (2 ^ k)) :
    ∀ a < 2 ^ n, g a = h a := by
  have g0 : g 0 = 0 := by have := hg 0 0; simpa using this
  have h0 : h 0 = 0 := by have := hh 0 0; simpa using this
  induction n with
  | zero => intro a ha; have : a = 0 := by simpa using ha
            subst this; rw [g0, h0]
  | succ n ih =>
    intro a ha
    rw [split_top a n ha, hg, hh, ih (fun k hk => hb k (by omega)) _ (Nat.mod_lt _ (by positivity))]
    split
    · rw [hb n (by omega)]
    · rw [g0, h0]

/-- The product of the polynomials `a` and `b` modulo `GF_POLYNOMIAL`. -/
def pmul (a b : Nat) : Nat := xsum (fun i => tx^[i] a) b 16

/-- The polynomial `x^i` modulo `GF_POLYNOMIAL`. -/
def pw (i : Nat) : Nat := tx^[i] 1

theorem pw_succ (n : Nat) : pw (n + 1) = tx (pw n) := by
  rw [pw, Function.iterate_succ_apply', pw]

theorem pmul_xor_left (a a' b : Nat) : pmul (a ^^^ a') b = pmul a b ^^^ pmul a' b := by
  unfold pmul
  rw [← xsum_fun_xor]
  congr 1
  funext i
  exact tx_iter_xor i a a'

theorem pmul_xor_right (a b b' : Nat) : pmul a (b ^^^ b') = pmul a b ^^^ pmul a b' :=
  xsum_xor _ _ _ _

theorem pmul_zero_left (b : Nat) : pmul 0 b = 0 := by
  have := pmul_xor_left 0 0 b
  simpa using this

theorem pmul_zero_right (a : Nat) : pmul a 0 = 0 := xsum_zero _ _

theorem pmul_lt (a b : Nat) (ha : a < 65536) : pmul a b < 65536 :=
  xsum_lt _ (fun i => tx_iter_lt i a ha) _ _

theorem xsum_double (a b n : Nat) :
    xsum (fun i => tx^[i] a) (2 * b) (n + 1) = tx (xsum (fun i => tx^[i] a) b n) := by
  induction n with
  | zero => simp [xsum, tx_zero]
  | succ n ih =>
    rw [xsum, ih, xsum, tx_xor]
    have : (2 * b).testBit (n + 1) = b.testBit n := by
      rw [Nat.mul_comm, show b * 2 = b * 2 ^ 1 from rfl, ← Nat.shiftLeft_eq]
      simp [Nat.testBit_shiftLeft]
    rw [this]
    cases b.testBit n
    · simp [tx_zero]
    · simp [Function.iterate_succ_apply']

/-- `x^16 = x^5 + x^3 + x^2 + 1` modulo `GF_POLYNOMIAL`. -/
theorem pmul_45 (a : Nat) (ha : a < 65536) : pmul a 45 = tx^[16] a := by
  apply lin_ext (fun a => pmul a 45) (tx^[16]) (fun a b => pmul_xor_left a b 45)
    (tx_iter_xor 16) 16 _ a ha
  decide +kernel

theorem pmul_tx (a b : Nat) (ha : a < 65536) : pmul a (tx b) = tx (pmul a b) := by
  unfold tx
  rw [pmul_xor_right]
  have h1 : pmul a (2 * b % 65536) = tx (xsum (fun i => tx^[i] a) b 15) := by
    unfold pmul
    rw [show (65536 : Nat) = 2 ^ 16 from rfl, xsum_mod _ _ _ _ (Nat.le_refl _), xsum_double]
  have h2 : pmul a b = xsum (fun i => tx^[i] a) b 15 ^^^ (if b.testBit 15 then tx^[15] a else 0) :=
    rfl
  rw [h1, h2]
  change _ = tx _
  rw [tx_xor]
  congr 1
  split
  · rw [pmul_45 a ha, Function.iterate_succ_apply']
  · rw [pmul_zero_right, tx_zero]

theorem pmul_one (a : Nat) : pmul a 1 = a := by
  have := xsum_two_pow (fun i => tx^[i] a) 0 16 (by decide)
  simpa [pmul] using this

theorem pmul_pw (a m : Nat) (ha : a < 65536) : pmul a (pw m) = tx^[m] a := by
  induction m with
  | zero => exact pmul_one a
  | succ m ih =>
    unfold pw at *
    rw [Function.iterate_succ_apply', pmul_tx a _ ha, ih, Function.iterate_succ_apply']

theorem pw_lt (i : Nat) : pw i < 65536 := tx_iter_lt i 1 (by decide)

theorem pmul_pw_pw (n m : Nat) : pmul (pw n) (pw m) = pw (n + m) := by
  rw [pmul_pw _ _ (pw_lt n), pw, pw, Nat.add_comm, Function.iterate_add_apply]

theorem pmul_two (a : Nat) (ha : a < 65536) : pmul a 2 = tx a := by
  have := pmul_pw a 1 ha
  rw [show pw 1 = 2 by decide] at this
  simpa using this

/-! ## The order of `x` -/

/-- `x^(257 j)` for `j` up to 255. -/
def chk : List Nat := [1, 788, 393, 34286, 16492, 44585, 6070, 63885, 50186, 26815, 63610, 50684, 27229, 64273, 17273, 44212, 37841, 15375, 10831, 53536, 5697, 63611, 50920, 27604, 32511, 789, 669, 33895, 50562, 60997, 47519, 60987, 15751, 44213, 37061, 15750, 44961, 37196, 47208, 61389, 16229, 45022, 5696, 64367, 51041, 60986, 16019, 44348, 5419, 32234, 392, 34554, 16869, 11207, 22490, 22436, 54204, 37170, 15472, 44355, 37415, 16109, 10532, 22437, 53416, 37051, 47518, 60719, 15374, 10587, 53417, 37807, 47127, 26817, 31842, 34674, 50975, 27170, 31773, 126, 33816, 17038, 44354, 37171, 16228, 44234, 6089, 32385, 34573, 16403, 10533, 21681, 53537, 5461, 63986, 17158, 11192, 53462, 5283, 64272, 16493, 44349, 5695, 31843, 33894, 50838, 61388, 15473, 44631, 37806, 47875, 26952, 63884, 50974, 26934, 32148, 34192, 50292, 60583, 47860, 26814, 64366, 50293, 61363, 47997, 60752, 47874, 27228, 63493, 17136, 10586, 54205, 37414, 15865, 10413, 53835, 37060, 16018, 44584, 5282, 63492, 16868, 10451, 22099, 53834, 37840, 16155, 11206, 21710, 22061, 22098, 53598, 37465, 47861, 27562, 64231, 16795, 45023, 5460, 64230, 17039, 44630, 37050, 47754, 60582, 47584, 26935, 32384, 33817, 16794, 44235, 5341, 32520, 739, 127, 34572, 17159, 10412, 53599, 37197, 47996, 60996, 47755, 61362, 47209, 60633, 16108, 10800, 22060, 21830, 53463, 6071, 64153, 50563, 60753, 47126, 27605, 32235, 668, 34675, 50187, 27563, 63987, 16402, 10801, 21816, 21711, 21817, 22491, 21680, 53813, 5340, 31772, 874, 34193, 51040, 60718, 16154, 10450, 21831, 54211, 5694, 32631, 34287, 17272, 44960, 37464, 47585, 27171, 32521, 503, 502, 738, 875, 34437, 50921, 26816, 32630, 34555, 17137, 10830, 53812, 6088, 32149, 34436, 50685, 26953, 64152, 50839, 60632, 15864, 11193, 54210, 5418, 32510, 1]

theorem chk_step : ∀ j < 255, tx^[257] (chk[j]!) = chk[j + 1]! := by decide +kernel

theorem pw_chk (j : Nat) (hj : j ≤ 255) : pw (257 * j) = chk[j]! := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 257 * (j + 1) = 257 + 257 * j by omega, pw, Function.iterate_add_apply]
    have := ih (by omega)
    rw [pw] at this
    rw [this, chk_step j (by omega)]

theorem pw_modulus : pw 65535 = 1 := pw_chk 255 (by decide)

theorem pw_periodic : Function.IsPeriodicPt tx 65535 1 := pw_modulus

theorem pw_period : Function.minimalPeriod tx 1 = 65535 := by
  have hd : Function.minimalPeriod tx 1 ∣ 65535 := pw_periodic.minimalPeriod_dvd
  have hp := Function.isPeriodicPt_minimalPeriod tx 1
  by_contra hne
  have hsmall : ∀ d, d ∣ 65535 → d ≠ 65535 → d ∣ 21845 ∨ d ∣ 13107 ∨ d ∣ 3855 ∨ d ∣ 255 := by
    intro d hd hne
    obtain ⟨k, hk⟩ := hd
    have hk1 : k ≠ 1 := by rintro rfl; omega
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hk1
    have hp' : p ∣ 3 * (5 * (17 * 257)) := ⟨d * m, by
      rw [show 3 * (5 * (17 * 257)) = 65535 from rfl, hk]; ring⟩
    have e : 65535 = p * (d * m) := by rw [hk]; ring
    rcases (Nat.Prime.dvd_mul hp).1 hp' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).1 h
      subst this
      exact Or.inl ⟨m, by omega⟩
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).1 h
      subst this
      exact Or.inr (Or.inl ⟨m, by omega⟩)
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).1 h
      subst this
      exact Or.inr (Or.inr (Or.inl ⟨m, by omega⟩))
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).1 h
      subst this
      exact Or.inr (Or.inr (Or.inr ⟨m, by omega⟩))
  have hfalse : ∀ n, Function.minimalPeriod tx 1 ∣ n → pw n = 1 := by
    intro n ⟨k, hk⟩
    subst hk
    exact hp.mul_const k
  rcases hsmall _ hd hne with h | h | h | h
  · have := hfalse _ h
    rw [show 21845 = 257 * 85 from rfl, pw_chk 85 (by decide)] at this
    revert this; decide
  · have := hfalse _ h
    rw [show 13107 = 257 * 51 from rfl, pw_chk 51 (by decide)] at this
    revert this; decide
  · have := hfalse _ h
    rw [show 3855 = 257 * 15 from rfl, pw_chk 15 (by decide)] at this
    revert this; decide
  · have := hfalse _ h
    revert this; unfold pw; decide +kernel

theorem pw_inj (i j : Nat) (hi : i < 65535) (hj : j < 65535) (h : pw i = pw j) : i = j := by
  apply Function.iterate_injOn_Iio_minimalPeriod (f := tx) (x := 1)
  · simpa [pw_period] using hi
  · simpa [pw_period] using hj
  · exact h

theorem pw_mod (n : Nat) : pw (n % 65535) = pw n := by
  have := Function.iterate_mod_minimalPeriod_eq (f := tx) (x := 1) (n := n)
  rw [pw_period] at this
  exact this

theorem pw_ne_zero (i : Nat) : pw i ≠ 0 := by
  intro h
  have h2 : pw (i + (65535 * (i + 1) - i)) = 0 := by
    rw [pw, Nat.add_comm, Function.iterate_add_apply]
    change tx^[_] (pw i) = 0
    rw [h, tx_iter_zero]
  rw [show i + (65535 * (i + 1) - i) = 65535 * (i + 1) by
    have : i ≤ 65535 * (i + 1) := by omega
    omega] at h2
  have h3 : pw (65535 * (i + 1)) = 1 := by
    have := pw_mod (65535 * (i + 1))
    rw [Nat.mul_mod_right] at this
    exact this.symm
  omega

/-- Every nonzero polynomial is a power of `x`: `x` generates the multiplicative group. -/
theorem pw_surj (s : Nat) (h0 : s ≠ 0) (hs : s < 65536) : ∃ j < 65535, pw j = s := by
  have hsub : (Finset.range 65535).image pw ⊆ Finset.Ico 1 65536 := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have := pw_ne_zero j
    have := pw_lt j
    simp; omega
  have hcard : ((Finset.range 65535).image pw).card = 65535 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact pw_inj i j (by simpa using hi) (by simpa using hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp)
  have : s ∈ (Finset.range 65535).image pw := by rw [heq]; simp; omega
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 this
  exact ⟨j, by simpa using hj, rfl⟩

/-! ## The Cantor basis -/

/-- `CANTOR_BASIS`. -/
def cantor : List Nat := [1, 44234, 15374, 5694, 50562, 60718, 37196, 16402, 27800, 4312, 27250,
  47360, 64952, 64308, 65336, 39198]

/-- The Cantor coordinates of `x^i` for `i < 16`. -/
def uncantor : List Nat := [1, 18064, 26072, 25296, 22324, 17904, 21432, 7736, 31918, 20024, 26376,
  49756, 31332, 40620, 4388, 21050]

/-- The polynomial of the element with Cantor coordinates `a`. -/
def toPoly (a : Nat) : Nat := xsum (fun i => cantor[i]!) a 16

/-- The Cantor coordinates of the polynomial `a`. -/
def ofPoly (a : Nat) : Nat := xsum (fun i => uncantor[i]!) a 16

theorem toPoly_xor (a b : Nat) : toPoly (a ^^^ b) = toPoly a ^^^ toPoly b := xsum_xor _ _ _ _

theorem ofPoly_xor (a b : Nat) : ofPoly (a ^^^ b) = ofPoly a ^^^ ofPoly b := xsum_xor _ _ _ _

theorem toPoly_zero : toPoly 0 = 0 := xsum_zero _ _

theorem ofPoly_zero : ofPoly 0 = 0 := xsum_zero _ _

theorem toPoly_lt (a : Nat) : toPoly a < 65536 := by
  apply xsum_lt
  intro i
  by_cases h : i < 16
  · revert i; decide
  · have : cantor.length ≤ i := by simpa [cantor] using h
    simp [this]

theorem ofPoly_lt (a : Nat) : ofPoly a < 65536 := by
  apply xsum_lt
  intro i
  by_cases h : i < 16
  · revert i; decide
  · have : uncantor.length ≤ i := by simpa [uncantor] using h
    simp [this]

theorem ofPoly_toPoly (a : Nat) (ha : a < 65536) : ofPoly (toPoly a) = a := by
  apply lin_ext (fun a => ofPoly (toPoly a)) id _ _ 16 _ a ha
  · intro a b; simp only [toPoly_xor, ofPoly_xor]
  · intro a b; rfl
  · decide +kernel

theorem toPoly_ofPoly (a : Nat) (ha : a < 65536) : toPoly (ofPoly a) = a := by
  apply lin_ext (fun a => toPoly (ofPoly a)) id _ _ 16 _ a ha
  · intro a b; simp only [toPoly_xor, ofPoly_xor]
  · intro a b; rfl
  · decide +kernel

theorem toPoly_inj (a b : Nat) (ha : a < 65536) (hb : b < 65536) (h : toPoly a = toPoly b) :
    a = b := by
  rw [← ofPoly_toPoly a ha, ← ofPoly_toPoly b hb, h]

theorem toPoly_one : toPoly 1 = 1 := by decide +kernel

end commonware_verification_reed_solomon.bits
