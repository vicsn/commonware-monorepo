module
public import CommonwareReedSolomon.LowBase
public import CommonwareReedSolomon.TransformClaims
public import CommonwareReedSolomon.ErasureLocator

/-! # The low-rate encoder

Production's `encode_low` (`rate/schedule.rs`), run on one element per shard, evaluates the
codeword polynomial: the polynomial of degree below the chunk size through the originals at the
points `0..original_count` and through zero up to the chunk size. Recovery element `i` is its
value at the point `chunk_size + i`. Proves the claims
`encode_low_evaluates_codeword_polynomial` and `encode_low_is_linear`. Checked; nothing here is
trusted. -/

namespace commonware_verification_reed_solomon.low_encode
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
open commonware_verification_reed_solomon.low
open commonware_verification_reed_solomon.transform_claims
open Polynomial
@[expose] public section
noncomputable section

/-! ## The schedule -/

theorem add_mul_mod (q c j : Nat) : (q * c + j) % c = j % c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

theorem copy_chunks_loop.spec (e : Work) (c rc cs : Std.Usize) (a : Nat → GF) (Q q : Nat)
    (hc : 0 < c.val) (hcs : cs.val = q * c.val) (hq : 1 ≤ q)
    (hQ1 : rc.val ≤ Q * c.val) (hQ2 : Q * c.val < rc.val + c.val)
    (hlen : Q * c.val ≤ e.elements.data.val.length)
    (hinv : ∀ p < cs.val, gw e p = a (p % c.val)) :
    rate.schedule.encode_low_copy_chunks_loop WInst e c rc cs ⦃ o => SameW e o ∧
      ∀ p < Q * c.val, gw o p = a (p % c.val) ⦄ := by
  unfold rate.schedule.encode_low_copy_chunks_loop
  have hsucc : (q + 1) * c.val = q * c.val + c.val := Nat.succ_mul q c.val
  have hcq : c.val ≤ q * c.val := Nat.le_mul_of_pos_left _ hq
  split
  · have hlt : cs.val < rc.val := by scalar_tac
    have hqQ : q < Q := Nat.lt_of_mul_lt_mul_right (a := c.val) (by omega)
    have hle : (q + 1) * c.val ≤ Q * c.val := Nat.mul_le_mul_right _ hqQ
    step with copy_within.spec e 0#usize cs c (by simp; omega) (by omega) as ⟨e1, hs1, hc1, hf1⟩
    step as ⟨cs1, hcs1⟩
    step with copy_chunks_loop.spec e1 c rc cs1 a Q (q + 1) hc (by omega) (by omega) hQ1 hQ2
      (by rw [hs1.1]; exact hlen) (by
        intro p hp
        by_cases hpc : p < cs.val
        · rw [hf1 p (Or.inl hpc)]
          exact hinv p hpc
        · have hj : p = cs.val + (p - cs.val) := by omega
          rw [hj, hc1 (p - cs.val) (by omega), hcs, add_mul_mod]
          rw [Nat.zero_add]
          exact hinv _ (by omega)) as ⟨o, hso, hv⟩
    exact ⟨hs1.trans hso, hv⟩
  · have hge : rc.val ≤ cs.val := by scalar_tac
    have hQq : Q ≤ q := by
      have : Q * c.val < (q + 1) * c.val := by omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have hle : Q * c.val ≤ q * c.val := Nat.mul_le_mul_right _ hQq
    step*
    exact ⟨SameW.refl e, fun p hp => hinv p (by omega)⟩
termination_by rc.val + c.val - cs.val
decreasing_by scalar_decr_tac

theorem full_chunks_loop.spec (e : Work) (c rc cs : Std.Usize) (a : Nat → GF) (k Q q : Nat)
    (hg : Good e) (hk : k ≤ 16) (hc : c.val = 2 ^ k) (hcs : cs.val = q * c.val)
    (hQ1 : rc.val ≤ Q * c.val) (hlen : Q * c.val ≤ e.elements.data.val.length)
    (hb : rc.val + c.val ≤ 65536) (hle : cs.val ≤ rc.val)
    (hdone : ∀ p < cs.val, gw e p = novEval a c.val (c.val + p))
    (hrest : ∀ p, cs.val ≤ p → p < Q * c.val → gw e p = a (p % c.val)) :
    rate.schedule.encode_low_full_chunks_loop WInst e c rc cs ⦃ res =>
      SameW e res.2 ∧ c.val ∣ res.1.val ∧ res.1.val ≤ rc.val ∧
      rc.val < res.1.val + c.val ∧
      (∀ p < res.1.val, gw res.2 p = novEval a c.val (c.val + p)) ∧
      ∀ p, res.1.val ≤ p → p < Q * c.val → gw res.2 p = a (p % c.val) ⦄ := by
  unfold rate.schedule.encode_low_full_chunks_loop
  have hsucc : (q + 1) * c.val = q * c.val + c.val := Nat.succ_mul q c.val
  have hcpos : 0 < c.val := by rw [hc]; exact Nat.two_pow_pos k
  step as ⟨i, hi⟩
  split
  · have hir : i.val ≤ rc.val := by scalar_tac
    step with fft.spec e cs c c i k hg hk hc (Nat.le_refl _) (by omega)
      (by rw [hi, hcs, ← hsucc]; exact Nat.dvd_mul_left _ _) (by omega) as ⟨e1, hs1, hf1, hv1⟩
    step with full_chunks_loop.spec e1 c rc i a k Q (q + 1) (hs1.good hg) hk hc (by omega) hQ1
      (by rw [hs1.1]; exact hlen) hb hir (by
        intro p hp
        by_cases hpc : p < cs.val
        · rw [hf1 p (Or.inl hpc)]
          exact hdone p hpc
        · have hj : p = cs.val + (p - cs.val) := by omega
          rw [hj, hv1 (p - cs.val) (by omega), hi]
          have e1 : cs.val + c.val + (p - cs.val) = c.val + (cs.val + (p - cs.val)) := by omega
          rw [e1]
          apply novEval_congr
          intro j hj'
          rw [hrest (cs.val + j) (by omega) (by omega), hcs, add_mul_mod, Nat.mod_eq_of_lt hj']) (by
        intro p hp1 hp2
        rw [hf1 p (Or.inr (by omega))]
        exact hrest p (by omega) hp2) as ⟨res, hsr, h1, h2, h3, h4, h5⟩
    exact ⟨hs1.trans hsr, h1, h2, h3, h4, h5⟩
  · have hir : rc.val < i.val := by scalar_tac
    step*
    exact ⟨SameW.refl e, by rw [hcs]; exact Nat.dvd_mul_left _ _, hle, by omega, hdone, hrest⟩
termination_by rc.val + c.val - cs.val
decreasing_by scalar_decr_tac

/-- Production's low-rate encoder evaluates the codeword polynomial. The work buffer holds the
originals at `0..oc` and has `Q` chunks of `np2 oc` shards, enough for `rc` recovery shards.
There are coefficients `a` of a polynomial of degree below the chunk size, in the novel basis,
whose values at the points below the chunk size are the originals followed by zeros, and
shard `i` below `rc` ends as its value at the point `np2 oc + i`. -/
theorem encode_low.spec (e : Work) (oc rc : Std.Usize) (Q : Nat) (hg : Good e)
    (hrc : 1 ≤ rc.val) (hsup : np2 oc.val + rc.val ≤ 65536)
    (hQ1 : rc.val ≤ Q * np2 oc.val) (hQ2 : Q * np2 oc.val < rc.val + np2 oc.val)
    (hlen : Q * np2 oc.val ≤ e.elements.data.val.length) :
    rate.schedule.encode_low WInst e oc rc ⦃ o => SameW e o ∧ ∃ a : Nat → GF,
      (∀ t < np2 oc.val, novEval a (np2 oc.val) t = if t < oc.val then gw e t else 0) ∧
      ∀ i < rc.val, gw o i = novEval a (np2 oc.val) (np2 oc.val + i) ⦄ := by
  unfold rate.schedule.encode_low
  have hle := le_np2 oc.val
  have hpos := np2_pos oc.val
  have hk : np2 oc.val = 2 ^ Nat.clog 2 oc.val := rfl
  generalize Nat.clog 2 oc.val = k at hk
  have hk16 : k ≤ 16 := by
    have : 2 ^ k ≤ 2 ^ 16 := by rw [← hk]; omega
    exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp this
  have h0 : (0#usize).val = 0 := rfl
  have hQ : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; omega
    · exact h
  have hcQ : np2 oc.val ≤ Q * np2 oc.val := Nat.le_mul_of_pos_left _ hQ
  step as ⟨c, hc⟩
  rw [← hc] at hsup hQ1 hQ2 hlen hle hpos hk hcQ ⊢
  step with zero.spec e oc c (by omega) (by omega) as ⟨w1, hs1, hz1, hf1⟩
  step with ifft.spec w1 0#usize c oc 0#usize k (hs1.good hg) hk16 hk hle
    (by rw [hs1.1, h0]; omega) (by rw [h0]; exact Nat.dvd_zero _) (by rw [h0]; omega) (by
      intro t ht1 ht2
      rw [h0, Nat.zero_add]
      exact hz1 t ht1 ht2) as ⟨w2, hs2, hf2, hv2⟩
  simp only [Nat.zero_add] at hv2 hf2
  step with copy_chunks_loop.spec w2 c rc c (gw w2) Q 1 hpos (by omega) (Nat.le_refl _) hQ1 hQ2
    (by rw [hs2.1, hs1.1]; exact hlen) (by
      intro p hp
      rw [Nat.mod_eq_of_lt hp]) as ⟨w3, hs3, hv3⟩
  have hg3 : Good w3 := hs3.good (hs2.good (hs1.good hg))
  have hl3 : w3.elements.data.val.length = e.elements.data.val.length := by
    rw [hs3.1, hs2.1, hs1.1]
  step with full_chunks_loop.spec w3 c rc 0#usize (gw w2) k Q 0 hg3 hk16 hk (by simp) hQ1
    (by rw [hl3]; exact hlen) (by omega) (by simp) (by intro p hp; simp at hp)
    (fun p _ hp => hv3 p hp) as ⟨cs, w4, hs4, hd4, hle4, hlt4, hdone4, hrest4⟩
  have hfin : ∀ t < c.val, novEval (gw w2) c.val t = if t < oc.val then gw e t else 0 := by
    intro t ht
    rw [hv2 t ht]
    split
    · rename_i h
      exact hf1 t (Or.inl h)
    · rename_i h
      exact hz1 t (by omega) ht
  have hsame4 : SameW e w4 := ((hs1.trans hs2).trans hs3).trans hs4
  obtain ⟨q4, hq4⟩ := hd4
  have hrm : rc.val % c.val = rc.val - cs.val := by
    rw [show rc.val = (rc.val - cs.val) + c.val * q4 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  step as ⟨last, hlast⟩
  split
  · have hl0 : 0 < last.val := by scalar_tac
    have hqQ : q4 < Q := Nat.lt_of_mul_lt_mul_left (a := c.val) (by
      rw [Nat.mul_comm c.val Q]; omega)
    have hle5 : c.val * (q4 + 1) ≤ Q * c.val := by
      rw [Nat.mul_comm c.val]
      exact Nat.mul_le_mul_right _ hqQ
    have hsucc : c.val * (q4 + 1) = c.val * q4 + c.val := Nat.mul_succ _ _
    have hQb : Q * c.val + c.val ≤ 65536 := by
      have h16 : 2 ^ (16 - k) * c.val = 65536 := by
        rw [hk, ← Nat.pow_add, Nat.sub_add_cancel hk16]
      have hQlt : Q < 2 ^ (16 - k) := Nat.lt_of_mul_lt_mul_right (a := c.val) (by
        rw [h16]; omega)
      have := Nat.mul_le_mul_right c.val (show Q + 1 ≤ 2 ^ (16 - k) from hQlt)
      rw [h16, Nat.succ_mul] at this
      exact this
    step as ⟨i, hi⟩
    step with fft.spec w4 cs c last i k (hsame4.good hg) hk16 hk (by omega)
      (by rw [hsame4.1]; omega) (by rw [hi, hq4, ← hsucc]; exact Nat.dvd_mul_right _ _)
      (by omega) as ⟨w5, hs5, hf5, hv5⟩
    refine ⟨hsame4.trans hs5, gw w2, hfin, ?_⟩
    intro j hj
    by_cases hjc : j < cs.val
    · rw [hf5 j (Or.inl hjc)]
      exact hdone4 j hjc
    · have hj' : j = cs.val + (j - cs.val) := by omega
      rw [hj', hv5 (j - cs.val) (by omega), hi]
      have e1 : cs.val + c.val + (j - cs.val) = c.val + (cs.val + (j - cs.val)) := by omega
      rw [e1]
      apply novEval_congr
      intro t ht
      rw [hrest4 (cs.val + t) (by omega) (by omega), hq4, Nat.mul_comm, add_mul_mod,
        Nat.mod_eq_of_lt ht]
  · have hl0 : last.val = 0 := by scalar_tac
    step*
    exact ⟨hsame4, gw w2, hfin, fun j hj => hdone4 j (by omega)⟩

/-! ## The codeword polynomial -/

/-- `f` is the low-rate codeword polynomial of the originals `v`: it has degree below the chunk
size `c`, its value at the point `t` is original `t` below `oc`, and it is zero at the points
from `oc` up to `c`. -/
def IsCodeword (f : GF[X]) (v : Nat → GF) (oc c : Nat) : Prop :=
  f.degree < c ∧ ∀ t < c, eval (w t) f = if t < oc then v t else 0

/-- There is at most one codeword polynomial. -/
theorem codeword_unique (f f' : GF[X]) (v : Nat → GF) (oc c : Nat) (hc : c ≤ 65536)
    (h : IsCodeword f v oc c) (h' : IsCodeword f' v oc c) : f = f' := by
  apply eq_of_eval_points f f' c h.1 h'.1 (Finset.range c)
  · intro x hx
    have := Finset.mem_range.mp hx
    omega
  · simp
  · intro x hx
    rw [h.2 x (Finset.mem_range.mp hx), h'.2 x (Finset.mem_range.mp hx)]

/-- There is a codeword polynomial. -/
theorem codeword_exists (v : Nat → GF) (oc c : Nat) (hc : c ≤ 65536) :
    ∃ f, IsCodeword f v oc c := by
  obtain ⟨p, hp1, hp2⟩ := erasure_locator.interpolate_exists (Finset.range c)
    (fun x hx => by have := Finset.mem_range.mp hx; omega) (fun t => if t < oc then v t else 0)
  rw [Finset.card_range] at hp1
  exact ⟨p, hp1, fun t ht => hp2 t (Finset.mem_range.mpr ht)⟩

/-- Coefficients in the novel basis with the codeword's values give the codeword polynomial. -/
theorem codeword_of_coefficients (a v : Nat → GF) (oc c : Nat) (hc : c ≤ 65536)
    (h : ∀ t < c, novEval a c t = if t < oc then v t else 0) : IsCodeword (nov a c) v oc c :=
  ⟨nov_degree_lt a c hc, fun t ht => by rw [nov_eval a c t (by omega)]; exact h t ht⟩

/-- Production's low-rate encoder evaluates the codeword polynomial of the originals at the
points `np2 oc + i`. -/
theorem encode_low.spec_polynomial (e : Work) (oc rc : Std.Usize) (Q : Nat) (hg : Good e)
    (hrc : 1 ≤ rc.val) (hsup : np2 oc.val + rc.val ≤ 65536)
    (hQ1 : rc.val ≤ Q * np2 oc.val) (hQ2 : Q * np2 oc.val < rc.val + np2 oc.val)
    (hlen : Q * np2 oc.val ≤ e.elements.data.val.length) :
    rate.schedule.encode_low WInst e oc rc ⦃ o => SameW e o ∧
      ∀ f, IsCodeword f (gw e) oc.val (np2 oc.val) →
        ∀ i < rc.val, gw o i = eval (w (np2 oc.val + i)) f ⦄ := by
  refine WP.spec_mono (encode_low.spec e oc rc Q hg hrc hsup hQ1 hQ2 hlen) ?_
  rintro o ⟨hs, a, ha, hv⟩
  refine ⟨hs, fun f hf i hi => ?_⟩
  rw [codeword_unique f (nov a (np2 oc.val)) (gw e) oc.val (np2 oc.val) (by omega) hf
    (codeword_of_coefficients a (gw e) oc.val (np2 oc.val) (by omega) ha),
    nov_eval a _ _ (by omega)]
  exact hv i hi

/-! ## The reference definitions -/

/-- Production's `low_supports` accepts counts with a chunk size. -/
theorem low_supports.spec (oc rc : Std.Usize) :
    rate.schedule.low_supports oc rc ⦃ b => b = true →
      ∃ c : Std.Usize, 1 ≤ oc.val ∧ 1 ≤ rc.val ∧ c.val = np2 oc.val ∧
        c.val + rc.val ≤ 65536 ⦄ := by
  unfold rate.schedule.low_supports
  simp only [engine.field.GF_ORDER]
  split
  · split
    · split
      · split
        · step with next_power_of_two.spec oc (by scalar_tac) as ⟨c, hc⟩
          have h65 : c.val ≤ 65536 := by
            rw [hc]
            exact np2_le_of_le_pow _ 16 (by scalar_tac)
          have hsz := usize_size_ge
          step as ⟨i1, hi1⟩
          intro hle
          have hle' : i1.val ≤ 65536 := by simpa using hle
          exact ⟨c, by scalar_tac, by scalar_tac, hc, by omega⟩
        · simp
      · simp
    · simp
  · simp

/-- The chunk size of supported counts. -/
theorem chunk_size.spec (oc c : Std.Usize) (hc : c.val = np2 oc.val) (h : c.val ≤ 65536) :
    rate.schedule.next_power_of_two oc ⦃ r => c = r ⦄ := by
  have := le_np2 oc.val
  step with next_power_of_two.spec oc (by omega) as ⟨r, hr⟩
  exact UScalar.eq_of_val_eq (by rw [hr, hc])

theorem next_multiple_of.spec (rc c : Std.Usize) (hc : 0 < c.val)
    (hb : rc.val + c.val ≤ 65536) :
    rate.schedule.next_multiple_of rc c ⦃ r => ∃ Q,
      r.val = Q * c.val ∧ rc.val ≤ Q * c.val ∧ Q * c.val < rc.val + c.val ⦄ := by
  unfold rate.schedule.next_multiple_of
  have hdm := Nat.div_add_mod rc.val c.val
  have hml := Nat.mod_lt rc.val hc
  step as ⟨last, hlast⟩
  split
  · have h0 : last.val = 0 := by scalar_tac
    step*
    exact ⟨rc.val / c.val, by rw [Nat.mul_comm]; omega, by rw [Nat.mul_comm]; omega,
      by rw [Nat.mul_comm]; omega⟩
  · have h0 : last.val ≠ 0 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    refine ⟨rc.val / c.val + 1, ?_, ?_, ?_⟩ <;> rw [Nat.succ_mul, Nat.mul_comm] <;> omega

/-- The number of shards of the encoder's work buffer is a number of whole chunks. -/
theorem low_encoder_work_count.spec (oc rc c : Std.Usize) (hc : c.val = np2 oc.val)
    (hb : rc.val + c.val ≤ 65536) :
    rate.schedule.low_encoder_work_count oc rc ⦃ r => ∃ Q,
      r.val = Q * c.val ∧ rc.val ≤ Q * c.val ∧ Q * c.val < rc.val + c.val ⦄ := by
  unfold rate.schedule.low_encoder_work_count
  step with chunk_size.spec oc c hc (by omega) as ⟨r, hr⟩
  subst hr
  exact next_multiple_of.spec rc c (by rw [hc]; exact np2_pos _) hb

theorem is_codeword_polynomial_low_loop.spec (coefs originals : Slice Std.U16)
    (oc c : Std.Usize) (exp log : Table) (holds : Bool) (x : Std.Usize)
    (ht : TableSpec exp log) (hoc : oc.val ≤ originals.val.length) (hc : c.val ≤ 65536) :
    formal.environment.model.reference.is_codeword_polynomial_low_loop coefs originals oc c exp log holds x ⦃ r =>
      r = true → holds = true ∧ ∀ y, x.val ≤ y → y < c.val →
        novEval (gs coefs) coefs.val.length y = if y < oc.val then gs originals y else 0 ⦄ := by
  unfold formal.environment.model.reference.is_codeword_polynomial_low_loop
  split
  · have hlt : x.val < c.val := by scalar_tac
    have hcont : ∀ expected : Std.U16,
        (w expected.val = if x.val < oc.val then gs originals x.val else 0) →
        (do
          let i ← lift (UScalar.cast .U16 x)
          let i1 ← formal.environment.model.reference.novel_basis_eval coefs i exp log
          let holds1 ← if i1 != expected then Result.ok false else Result.ok holds
          let x1 ← x + 1#usize
          formal.environment.model.reference.is_codeword_polynomial_low_loop coefs originals oc c exp log
            holds1 x1) ⦃ r =>
          r = true → holds = true ∧ ∀ y, x.val ≤ y → y < c.val →
            novEval (gs coefs) coefs.val.length y =
              if y < oc.val then gs originals y else 0 ⦄ := by
      intro expected hexp
      step as ⟨i, hi⟩
      have hiv : i.val = x.val := cast_point x i x.val (by omega) rfl hi
      step with novel_basis_eval_loop.spec coefs i exp log 0#u16 0#usize ht (by simp)
        (by simp [novEval]) as ⟨i1, hi1⟩
      split
      · step as ⟨x1, hx1⟩
        step with is_codeword_polynomial_low_loop.spec coefs originals oc c exp log false x1
          ht hoc hc as ⟨r, hr⟩
        have hrt : r = true := by assumption
        exact absurd (hr hrt).1 (by decide)
      · have heq : i1 = expected := by
          have h : ¬ (i1 != expected) = true := by assumption
          exact UScalar.eq_of_val_eq (by simpa using h)
        step as ⟨x1, hx1⟩
        step with is_codeword_polynomial_low_loop.spec coefs originals oc c exp log holds x1
          ht hoc hc as ⟨r, hr⟩
        have hrt : r = true := by assumption
        obtain ⟨h1, h2⟩ := hr hrt
        refine ⟨h1, fun y hy1 hy2 => ?_⟩
        by_cases hyx : y = x.val
        · rw [hyx, ← hexp, ← heq, hi1, hiv]
        · exact h2 y (by omega) hy2
    split
    · have hxo : x.val < oc.val := by scalar_tac
      step as ⟨expected, hexp⟩
      exact hcont expected (by rw [hexp, gs_index _ _ (by omega)]; simp [hxo])
    · have hxo : ¬ x.val < oc.val := by scalar_tac
      simp only [Std.bind_ok]
      exact hcont 0#u16 (by simp [hxo])
  · have hge : c.val ≤ x.val := by scalar_tac
    step*
termination_by c.val - x.val
decreasing_by all_goals scalar_decr_tac

/-- What `is_codeword_polynomial_low` accepts: `c` coefficients whose polynomial has the
codeword's values at the points below `c`. -/
theorem is_codeword_polynomial_low.spec (coefs originals : Slice Std.U16) (oc c : Std.Usize)
    (exp log : Table) (ht : TableSpec exp log) (hoc : oc.val ≤ originals.val.length)
    (hc : c.val ≤ 65536) :
    formal.environment.model.reference.is_codeword_polynomial_low coefs originals oc c exp log ⦃ r =>
      r = true → coefs.val.length = c.val ∧ ∀ y < c.val,
        novEval (gs coefs) c.val y = if y < oc.val then gs originals y else 0 ⦄ := by
  unfold formal.environment.model.reference.is_codeword_polynomial_low
  dsimp only
  step with is_codeword_polynomial_low_loop.spec coefs originals oc c exp log _ 0#usize ht hoc
    hc as ⟨r, hr⟩
  have hrt : r = true := by assumption
  obtain ⟨h1, h2⟩ := hr hrt
  have hl : coefs.val.length = c.val := by
    have : coefs.len = c := by simpa using h1
    rw [← this]
    simp
  refine ⟨hl, fun y hy => ?_⟩
  rw [← hl]
  exact h2 y (by simp) (by omega)

/-! ## The harness -/

theorem xor_elements_low_loop.spec (a b : Slice Std.U16) (sum : alloc.vec.Vec Std.U16)
    (i : Std.Usize) (hi : i.val ≤ a.val.length) (hab : a.val.length ≤ b.val.length)
    (hs : sum.val.length = i.val) (hinv : ∀ j < i.val, gv sum j = gs a j + gs b j) :
    formal.environment.harness.xor_elements_low_loop a b sum i ⦃ r =>
      r.val.length = a.val.length ∧ ∀ j < a.val.length, gv r j = gs a j + gs b j ⦄ := by
  unfold formal.environment.harness.xor_elements_low_loop
  dsimp only
  split
  · have hlt : i.val < a.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with alloc.vec.Vec.push_spec sum i4 (by scalar_tac) as ⟨sum1, hs1⟩
    step as ⟨i5, hi5⟩
    exact xor_elements_low_loop.spec a b sum1 i5 (by omega) hab (by rw [hs1]; simp; omega) (by
      intro j hj
      by_cases hji : j < i.val
      · rw [← hinv j hji]
        unfold gv
        rw [hs1]
        simp [List.getElem?_append_left (show j < sum.val.length by omega)]
      · have hje : j = i.val := by omega
        subst hje
        rw [← gs_index a _ (by omega), ← gs_index b _ (by omega), ← hi2, ← hi3,
          ← w_xor_u16, ← hi4]
        unfold gv
        rw [hs1]
        simp [← hs])
  · have he : i.val = a.val.length := by scalar_tac
    step*
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

/-! ## The claims -/

theorem gw_mk (data : alloc.vec.Vec Std.U16) (exp log : Table) (skew : SkewT) (j : Nat) :
    gw { elements := { data := data, exp := exp, log := log }, skew := skew } j = gv data j :=
  rfl

theorem encode_low_evaluates_codeword_polynomial_true (input : formal.claims.inputs.EncodeLowEvaluatesCodewordPolynomial) :
    formal.claims.encode_low_evaluates_codeword_polynomial input = RustM.ok true := by
  obtain ⟨work, oc, rc, coefs, i⟩ := input
  apply ok_true
  unfold formal.claims.encode_low_evaluates_codeword_polynomial
  simp only [clone.bind_vec_clone_u16, bind_element_work_new]
  step with low_supports.spec as ⟨b, hb⟩
  split
  · obtain ⟨c, hoc, hrc, hc, hsup⟩ := hb (by assumption)
    step with low_encoder_work_count.spec oc rc c hc (by omega) as ⟨n, Q, hn, hQ1, hQ2⟩
    split
    · have hlenw : work.val.length = Q * c.val := by
        rw [← hn]
        have h : work.len = n := by assumption
        rw [← h]
        simp
      simp only [Std.bind_ok]
      split
      · have hi : i.val < rc.val := by
          have h : decide (i < rc) = true := by assumption
          simp only [decide_eq_true_eq] at h
          scalar_tac
        have hcQ : c.val ≤ Q * c.val := Nat.le_mul_of_pos_left _ (by
          rcases Nat.eq_zero_or_pos Q with h | h
          · subst h; omega
          · exact h)
        step with chunk_size.spec oc c hc (by omega) as ⟨c', hc'⟩
        subst hc'
        step as ⟨tables, htab⟩
        step as ⟨skew, hsk⟩
        step with is_codeword_polynomial_low.spec coefs.deref work.deref oc c tables.exp
          tables.log htab (by rw [deref_val]; have := le_np2 oc.val; omega) (by omega)
          as ⟨b1, hb1⟩
        split
        · obtain ⟨hcl, hcv⟩ := hb1 (by assumption)
          rw [hc] at hsup hQ1 hQ2 hlenw
          step with encode_low.spec
            { elements := { data := work, exp := tables.exp, log := tables.log }, skew := skew }
            oc rc Q ⟨htab, hsk⟩ hrc hsup hQ1 hQ2
            (by show Q * np2 oc.val ≤ work.val.length; omega) as ⟨ew, hs, a, ha, hv⟩
          step as ⟨i1, hi1⟩
          step as ⟨x, hx⟩
          have hlen2 : i.val < ew.elements.data.val.length := by
            rw [hs.1]
            show i.val < work.val.length
            omega
          step as ⟨i2, hi2⟩
          step with novel_basis_eval_loop.spec coefs.deref x tables.exp tables.log 0#u16 0#usize
            htab (by simp) (by simp [novEval]) as ⟨i3, hi3⟩
          simp only [decide_eq_true_eq]
          apply UScalar.eq_of_val_eq
          apply w_inj _ _ (by scalar_tac) (by scalar_tac)
          have hxv : x.val = c.val + i.val := cast_point i1 x _ (by omega) hi1 hx
          rw [hi3, hi2, gv_index ew.elements.data _ hlen2, hxv, hcl, hc]
          show gw ew i.val = _
          rw [hv i.val hi]
          apply novEval_congr
          apply novEval_block_inj a (gs coefs.deref) (np2 oc.val) 0 (by omega)
          intro t ht
          rw [Nat.zero_add, ha t ht, ← hc, hcv t (by omega), gs_deref]
          rfl
        · step*
      · step*
    · step*
  · step*

theorem encode_low_is_linear_true (input : formal.claims.inputs.EncodeLowIsLinear) :
    formal.claims.encode_low_is_linear input = RustM.ok true := by
  obtain ⟨a, b, oc, rc, i⟩ := input
  apply ok_true
  unfold formal.claims.encode_low_is_linear
  simp only [clone.bind_vec_clone_u16, bind_element_work_new]
  step with low_supports.spec as ⟨b1, hb1⟩
  split
  · obtain ⟨c, hoc, hrc, hc, hsup⟩ := hb1 (by assumption)
    step with low_encoder_work_count.spec oc rc c hc (by omega) as ⟨n, Q, hn, hQ1, hQ2⟩
    split
    · have hlena : a.val.length = Q * c.val := by
        rw [← hn]
        have h : a.len = n := by assumption
        rw [← h]
        simp
      split
      · have hlenb : b.val.length = a.val.length := by
          have h : b.len = a.len := by assumption
          have := congrArg UScalar.val h
          simpa using this
        simp only [Std.bind_ok]
        split
        · have hi : i.val < rc.val := by
            have h : decide (i < rc) = true := by assumption
            simp only [decide_eq_true_eq] at h
            scalar_tac
          have hcQ : c.val ≤ Q * c.val := Nat.le_mul_of_pos_left _ (by
            rcases Nat.eq_zero_or_pos Q with h | h
            · subst h; omega
            · exact h)
          have hle := le_np2 oc.val
          step as ⟨tables, htab⟩
          step as ⟨skew, hsk⟩
          step with xor_elements_low_loop.spec a.deref b.deref (alloc.vec.Vec.new Std.U16) 0#usize
            (by simp) (by rw [deref_val, deref_val]; omega) (by simp)
            (by intro j hj; simp at hj) as ⟨sum, hsl, hsv⟩
          rw [deref_val] at hsl
          rw [hc] at hsup hQ1 hQ2 hlena hcQ
          step with encode_low.spec
            { elements := { data := a, exp := tables.exp, log := tables.log }, skew := skew }
            oc rc Q ⟨htab, hsk⟩ hrc hsup hQ1 hQ2
            (by show Q * np2 oc.val ≤ a.val.length; omega) as ⟨ea, hsa, ca, hca, hva⟩
          step with encode_low.spec
            { elements := { data := b, exp := tables.exp, log := tables.log }, skew := skew }
            oc rc Q ⟨htab, hsk⟩ hrc hsup hQ1 hQ2
            (by show Q * np2 oc.val ≤ b.val.length; omega) as ⟨eb, hsb, cb, hcb, hvb⟩
          step with encode_low.spec
            { elements := { data := sum, exp := tables.exp, log := tables.log }, skew := skew }
            oc rc Q ⟨htab, hsk⟩ hrc hsup hQ1 hQ2
            (by show Q * np2 oc.val ≤ sum.val.length; omega) as ⟨es, hss, cs, hcs, hvs⟩
          have hla : i.val < ea.elements.data.val.length := by
            rw [hsa.1]
            show i.val < a.val.length
            omega
          have hlb : i.val < eb.elements.data.val.length := by
            rw [hsb.1]
            show i.val < b.val.length
            omega
          have hls : i.val < es.elements.data.val.length := by
            rw [hss.1]
            show i.val < sum.val.length
            omega
          step as ⟨i1, hi1⟩
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          simp only [decide_eq_true_eq]
          apply UScalar.eq_of_val_eq
          apply w_inj _ _ (by scalar_tac) (by scalar_tac)
          rw [hi4, w_xor_u16, hi1, hi2, hi3, gv_index _ _ hls, gv_index _ _ hla,
            gv_index _ _ hlb]
          show gw es i.val = gw ea i.val + gw eb i.val
          rw [hvs i.val hi, hva i.val hi, hvb i.val hi, ← novEval_add]
          apply novEval_congr
          apply novEval_block_inj cs (fun j => ca j + cb j) (np2 oc.val) 0 (by omega)
          intro t ht
          rw [Nat.zero_add, novEval_add, hcs t ht, hca t ht, hcb t ht]
          split
          · rw [gw_mk, gw_mk, gw_mk, hsv t (by rw [deref_val]; omega), gs_deref, gs_deref]
          · rw [add_zero]
        · step*
      · step*
    · step*
  · step*

end
end
end commonware_verification_reed_solomon.low_encode
