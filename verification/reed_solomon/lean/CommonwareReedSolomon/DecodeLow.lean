module
public import CommonwareReedSolomon.EncodeLow
public import CommonwareReedSolomon.Fwht
public import CommonwareReedSolomon.LocatorLow

/-! # The low-rate decoder

Production's `decode_low` (`rate/schedule.rs`), run on one element per shard, restores every
erased shard of a codeword from any `original_count` of its shards, given the logarithms of the
erasure locator. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.low_decode
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
open commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.erasure_locator
open commonware_verification_reed_solomon.low
open commonware_verification_reed_solomon.low_encode
open commonware_verification_reed_solomon.transform_claims
open commonware_verification_reed_solomon.locator_field (locProd locProd_of_not_mem
  locProd_ne_zero)
open commonware_verification_reed_solomon.fwht (sget sget_index sget_lt ifp ifn)
open Polynomial Finset
@[expose] public section
noncomputable section

/-! ## The erased set -/

/-- The positions that hold a received shard: those of the originals below `oc` and of the
recovery shards from `c` up to `stop` that the flags mark. -/
def receivedSet (f : formal.environment.model.rate.Flags) (oc c stop : Nat) : Finset Nat :=
  (range stop).filter (fun i => (i < oc ∨ c ≤ i) ∧ flag f i = true)

theorem mem_receivedSet (f : formal.environment.model.rate.Flags) (oc c stop i : Nat) :
    i ∈ receivedSet f oc c stop ↔ i < stop ∧ (i < oc ∨ c ≤ i) ∧ flag f i = true := by
  simp [receivedSet]

/-- The known positions are the received ones and the padding of the originals. -/
theorem card_known (f : formal.environment.model.rate.Flags) (oc c stop : Nat)
    (hc : c ≤ stop) : (known f oc c stop).card = (receivedSet f oc c stop).card + (c - oc) := by
  have hu : known f oc c stop = receivedSet f oc c stop ∪ Ico oc c := by
    ext i
    rw [mem_union, mem_known, mem_receivedSet, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : oc ≤ i ∧ i < c
      · exact Or.inr hp
      · exact Or.inl ⟨h1, by omega, h2.resolve_right hp⟩
    · rintro (h | h)
      · exact ⟨h.1, Or.inl h.2.2⟩
      · exact ⟨by omega, Or.inr h⟩
  rw [hu, card_union_of_disjoint, Nat.card_Ico]
  rw [disjoint_left]
  intro i hi hi'
  rw [mem_receivedSet] at hi
  rw [mem_Ico] at hi'
  omega

theorem card_erasedLow (f : formal.environment.model.rate.Flags) (oc c stop n : Nat) (hsn : stop ≤ n) :
    (erasedLow f oc c stop n).card + (known f oc c stop).card = n := by
  have hsub : known f oc c stop ⊆ range n := by
    intro i hi
    rw [mem_known] at hi
    exact mem_range.mpr (by omega)
  unfold erasedLow
  rw [card_sdiff_add_card_eq_card hsub, card_range]

/-- The product of the codeword polynomial and the erasure locator fits the decoding transform
when at least `oc` shards are received. -/
theorem decode_degree (a : Nat → GF) (f : formal.environment.model.rate.Flags) (oc c stop n : Nat)
    (hc : c ≤ 65536) (hoc : oc ≤ c) (hcs : c ≤ stop) (hsn : stop ≤ n)
    (hcount : oc ≤ (receivedSet f oc c stop).card) :
    (nov a c * loc (erasedLow f oc c stop n)).degree < n := by
  apply mul_loc_degree_lt
  have h1 := card_known f oc c stop hcs
  have h2 := card_erasedLow f oc c stop n hsn
  refine lt_of_lt_of_le (nov_degree_lt a c hc) ?_
  exact_mod_cast (by omega : c ≤ n - (erasedLow f oc c stop n).card)

/-- Between the transforms: if the buffer holds the coefficients of `F * loc E` plus those of
its derivative, the FFT gives at an erased point the value of `F` times the derivative of the
locator. -/
theorem decode_transform (F : GF[X]) (E : Finset Nat) (n : Nat) (hn : n ≤ 65536)
    (hdeg : (F * loc E).degree < n) (v5 v6 : Nat → GF)
    (h5 : ∀ t < n, novEval v5 n t = eval (w t) (F * loc E))
    (h6 : ∀ k < n, v6 k = v5 k + derivCoeff v5 n k) (t : Nat) (ht : t < n) (htE : t ∈ E) :
    novEval v6 n t = eval (w t) F * locProd E t := by
  obtain ⟨b, hb⟩ := nov_exists _ n hn hdeg
  have hvb : ∀ j < n, v5 j = b j := novEval_block_inj v5 b n 0 (by omega) (fun u hu => by
    rw [Nat.zero_add, h5 u hu, hb, nov_eval b n u (by omega)])
  have hG : nov v5 n = F * loc E := by
    rw [hb]
    exact nov_congr _ _ _ hvb
  rw [derivative.novEval_derivative_at_root v5 v6 n t (by omega) h6 (by
      rw [h5 t ht, eval_mul, loc_eval_of_mem E t htE, mul_zero]),
    ← nov_derivative_eval v5 n t (by omega), hG, derivative_mul_loc_eval F E t htE,
    loc_derivative_eval E t htE]
  rfl

theorem gx_eq (l : Nat) : transform.gx l = locator_field.gx l := rfl

/-- Dividing by the locator's derivative through the negated logarithm. -/
theorem reveal_value (v : Nat) (hv : v < 65536) (L x : GF) (hL : locator_field.gx v = L)
    (hne : L ≠ 0) : transform.gx (65535 - v) * (x * L) = x := by
  rw [gx_eq, locator_field.gx_inv v (by omega), hL, mul_comm, mul_assoc, mul_inv_cancel₀ hne,
    mul_one]

/-! ## The schedule -/

theorem scale_received_loop.spec (e : Work) (er : Slice Std.U16)
    (f : formal.environment.model.rate.Flags) (stop i : Std.Usize) (hg : Good e)
    (hs : stop.val ≤ e.elements.data.val.length) (hel : stop.val ≤ er.val.length) :
    rate.schedule.scale_received_loop WInst RInst e er f stop i ⦃ o => SameW e o ∧
      (∀ j, i.val ≤ j → j < stop.val →
        gw o j = if flag f j = true then transform.gx (sget er j) * gw e j else 0) ∧
      ∀ j, (j < i.val ∨ stop.val ≤ j) → gw o j = gw e j ⦄ := by
  unfold rate.schedule.scale_received_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hfl : flag f i.val = true := by rwa [← hb]
      step as ⟨l, hl⟩
      have hl' : l.val = sget er i.val := by
        rw [hl]
        exact sget_index er i (by omega)
      step with mul.spec e i l hg (by omega) as ⟨e1, hs1, hm1, hf1⟩
      step as ⟨i1, hi1⟩
      step with scale_received_loop.spec e1 er f stop i1 (hs1.good hg)
        (by rw [hs1.1]; exact hs) hel as ⟨o, hso, hv, hf⟩
      refine ⟨hs1.trans hso, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hji : j = i.val
        · rw [hji, hf _ (Or.inl (by omega)), hm1, hfl, hl']
          rfl
        · rw [hv j (by omega) hj2, hf1 j hji]
      · intro j hj
        rw [hf j (by omega), hf1 j (by omega)]
    · have hfl : ¬ flag f i.val = true := by rwa [← hb]
      step with clear.spec e i (by omega) as ⟨e1, hs1, hc1, hf1⟩
      step as ⟨i1, hi1⟩
      step with scale_received_loop.spec e1 er f stop i1 (hs1.good hg)
        (by rw [hs1.1]; exact hs) hel as ⟨o, hso, hv, hf⟩
      refine ⟨hs1.trans hso, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hji : j = i.val
        · rw [hji, hf _ (Or.inl (by omega)), hc1]
          simp [hfl]
        · rw [hv j (by omega) hj2, hf1 j hji]
      · intro j hj
        rw [hf j (by omega), hf1 j (by omega)]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    exact ⟨SameW.refl e, fun j h1 h2 => by omega, fun _ _ => trivial⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem reveal_missing_loop.spec (e : Work) (er : Slice Std.U16)
    (f : formal.environment.model.rate.Flags) (stop i : Std.Usize) (hg : Good e)
    (hs : stop.val ≤ e.elements.data.val.length) (hel : stop.val ≤ er.val.length) :
    rate.schedule.reveal_missing_loop WInst RInst e er f stop i ⦃ o => SameW e o ∧
      (∀ j, i.val ≤ j → j < stop.val →
        gw o j = if flag f j = true then gw e j
          else transform.gx (65535 - sget er j) * gw e j) ∧
      ∀ j, (j < i.val ∨ stop.val ≤ j) → gw o j = gw e j ⦄ := by
  unfold rate.schedule.reveal_missing_loop
  simp only [engine.field.GF_MODULUS]
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hfl : flag f i.val = true := by rwa [← hb]
      simp only [Std.bind_ok]
      step as ⟨i1, hi1⟩
      step with reveal_missing_loop.spec e er f stop i1 hg hs hel as ⟨o, hso, hv, hf⟩
      refine ⟨hso, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hji : j = i.val
        · rw [hji, hf _ (Or.inl (by omega))]
          simp [hfl]
        · exact hv j (by omega) hj2
      · intro j hj
        exact hf j (by omega)
    · have hfl : ¬ flag f i.val = true := by rwa [← hb]
      step as ⟨l, hl⟩
      have hl' : l.val = sget er i.val := by
        rw [hl]
        exact sget_index er i (by omega)
      have hlt16 := sget_lt er i.val
      step as ⟨l2, hl2⟩
      step with mul.spec e i l2 hg (by omega) as ⟨e1, hs1, hm1, hf1⟩
      step as ⟨i1, hi1⟩
      step with reveal_missing_loop.spec e1 er f stop i1 (hs1.good hg)
        (by rw [hs1.1]; exact hs) hel as ⟨o, hso, hv, hf⟩
      refine ⟨hs1.trans hso, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hji : j = i.val
        · rw [hji, hf _ (Or.inl (by omega)), hm1, hl2, hl']
          simp [hfl]
        · rw [hv j (by omega) hj2, hf1 j hji]
      · intro j hj
        rw [hf j (by omega), hf1 j (by omega)]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    exact ⟨SameW.refl e, fun j h1 h2 => by omega, fun _ _ => trivial⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The scaled received shards, with zeros elsewhere, are the values of the codeword polynomial
times the erasure locator at every point of the transform. After the IFFT, the derivative and
the FFT, every erased position below `stop` holds the value of the codeword polynomial times
the derivative of the locator. -/
theorem decode_domain.spec (e : Work) (er : Slice Std.U16) (f : formal.environment.model.rate.Flags)
    (oc c stop : Std.Usize) (k : Nat) (a : Nat → GF) (hg : Good e) (hk : k ≤ 16)
    (hn : e.elements.data.val.length = 2 ^ k) (hoc : oc.val ≤ c.val) (hc : c.val ≤ 65536)
    (hcs : c.val ≤ stop.val) (hsn : stop.val ≤ 2 ^ k) (hel : stop.val ≤ er.val.length)
    (hlog : ∀ i < stop.val, locator_field.gx (sget er i) =
      locProd (erasedLow f oc.val c.val stop.val (2 ^ k)) i)
    (hcount : oc.val ≤ (receivedSet f oc.val c.val stop.val).card)
    (hval : ∀ i ∈ receivedSet f oc.val c.val stop.val, gw e i = novEval a c.val i)
    (hpad : ∀ t, oc.val ≤ t → t < c.val → novEval a c.val t = 0) :
    rate.schedule.decode_domain WInst RInst e er f oc c stop ⦃ o => SameW e o ∧
      ∀ t < stop.val, t ∈ erasedLow f oc.val c.val stop.val (2 ^ k) →
        gw o t = novEval a c.val t * locProd (erasedLow f oc.val c.val stop.val (2 ^ k)) t ⦄ := by
  unfold rate.schedule.decode_domain
  have h16 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  generalize hE : erasedLow f oc.val c.val stop.val (2 ^ k) = E at hlog ⊢
  have hmem : ∀ i, i ∈ E ↔ i < 2 ^ k ∧
      ¬ (i < stop.val ∧ (flag f i = true ∨ (oc.val ≤ i ∧ i < c.val))) := by
    intro i
    rw [← hE]
    exact mem_erasedLow _ _ _ _ _ _
  have hdeg : (nov a c.val * loc E).degree < (2 ^ k : Nat) := by
    rw [← hE]
    exact decode_degree a f oc.val c.val stop.val (2 ^ k) hc hoc hcs hsn hcount
  step as ⟨wc, hwc⟩
  step with scale_received_loop.spec e er f oc 0#usize hg (by omega) (by omega)
    as ⟨w1, hs1, hv1, hf1⟩
  step with zero.spec w1 oc c (by rw [hs1.1]; omega) as ⟨w2, hs2, hz2, hf2⟩
  have hs12 := hs1.trans hs2
  step with scale_received_loop.spec w2 er f stop c (hs12.good hg) (by rw [hs12.1]; omega)
    hel as ⟨w3, hs3, hv3, hf3⟩
  have hs13 := hs12.trans hs3
  step with zero.spec w3 stop wc (by rw [hs13.1]; omega) as ⟨w4, hs4, hz4, hf4⟩
  have hs14 := hs13.trans hs4
  have hscaled : ∀ i, flag f i = true → i ∈ receivedSet f oc.val c.val stop.val →
      transform.gx (sget er i) * gw e i = eval (w i) (nov a c.val * loc E) := by
    intro i hfl hi
    have hi' := (mem_receivedSet _ _ _ _ _).mp hi
    have hnE : i ∉ E := by
      rw [hmem]
      exact fun h => h.2 ⟨hi'.1, Or.inl hfl⟩
    rw [gx_eq, hlog i hi'.1, hval i hi, eval_mul, loc_eval, nov_eval a _ _ (by omega),
      locProd_of_not_mem E i hnE, mul_comm]
    rfl
  have hzero : ∀ i, i ∈ E → eval (w i) (nov a c.val * loc E) = 0 := by
    intro i hi
    rw [eval_mul, loc_eval_of_mem E i hi, mul_zero]
  have hV : ∀ i < 2 ^ k, gw w4 i = eval (w i) (nov a c.val * loc E) := by
    intro i hi
    by_cases h1 : i < oc.val
    · rw [hf4 i (Or.inl (by omega)), hf3 i (Or.inl (by omega)), hf2 i (Or.inl h1),
        hv1 i (by simp) h1]
      split
      · rename_i hfl
        exact hscaled i hfl ((mem_receivedSet _ _ _ _ _).mpr ⟨by omega, Or.inl h1, hfl⟩)
      · rename_i hfl
        exact (hzero i ((hmem i).mpr ⟨hi, fun h => by
          rcases h.2 with h | h
          · exact hfl h
          · omega⟩)).symm
    · by_cases h2 : i < c.val
      · rw [hf4 i (Or.inl (by omega)), hf3 i (Or.inl h2), hz2 i (by omega) h2, eval_mul,
          nov_eval a _ _ (by omega), hpad i (by omega) h2, zero_mul]
      · by_cases h3 : i < stop.val
        · rw [hf4 i (Or.inl h3), hv3 i (by omega) h3, hf2 i (Or.inr (by omega)),
            hf1 i (Or.inr (by omega))]
          split
          · rename_i hfl
            exact hscaled i hfl
              ((mem_receivedSet _ _ _ _ _).mpr ⟨h3, Or.inr (by omega), hfl⟩)
          · rename_i hfl
            exact (hzero i ((hmem i).mpr ⟨hi, fun h => by
              rcases h.2 with h | h
              · exact hfl h
              · omega⟩)).symm
        · rw [hz4 i (by omega) (by omega)]
          exact (hzero i ((hmem i).mpr ⟨hi, fun h => by omega⟩)).symm
  step with ifft.spec w4 0#usize wc stop 0#usize k (hs14.good hg) hk (by omega) (by omega)
    (by rw [hs14.1]; simp; omega) (by simp) (by simp; omega) (by
      intro t ht1 ht2
      have h0 : (0#usize).val = 0 := rfl
      rw [h0, Nat.zero_add]
      exact hz4 t ht1 ht2) as ⟨w5, hs5, hf5, hv5⟩
  have hs15 := hs14.trans hs5
  step with formal_derivative.spec w5 (by rw [hs15.1]; omega) as ⟨w6, hs6, hv6⟩
  have hs16 := hs15.trans hs6
  step with fft.spec w6 0#usize wc stop 0#usize k (hs16.good hg) hk (by omega) (by omega)
    (by rw [hs16.1]; simp; omega) (by simp) (by simp; omega) as ⟨w7, hs7, hf7, hv7⟩
  simp only [Nat.zero_add] at hv5 hv7
  refine ⟨hs16.trans hs7, fun t ht htE => ?_⟩
  rw [hv7 t ht, hwc, hn, ← nov_eval a c.val t (by omega)]
  apply decode_transform (nov a c.val) E (2 ^ k) h16 hdeg (gw w5) (gw w6) _ _ t (by omega) htE
  · intro u hu
    rw [← hV u hu, ← hv5 u (by omega), hwc, hn]
  · intro j hj
    have := hv6 j (by rw [hs15.1]; omega)
    rw [hs15.1, hn] at this
    exact this

/-- Production's low-rate decoder restores the erased shards of a codeword. The work buffer has
`2^k` shards. `a` are the coefficients of the codeword polynomial in the novel basis: its values
at the padding points `oc..np2 oc` are zero, and every received position holds its value there.
`er` holds the logarithms of the erasure locator below the domain end. If at least `oc` shards
are received, every missing original position ends as the value of the polynomial there, and
with `cr` so does every missing recovery position. -/
theorem decode_low.spec (e : Work) (oc rc : Std.Usize) (er : Slice Std.U16)
    (f : formal.environment.model.rate.Flags) (cr : Bool) (k : Nat) (a : Nat → GF) (hg : Good e)
    (hk : k ≤ 16) (hn : e.elements.data.val.length = 2 ^ k)
    (hsup : np2 oc.val + rc.val ≤ 65536) (hsn : np2 oc.val + rc.val ≤ 2 ^ k)
    (hel : np2 oc.val + rc.val ≤ er.val.length)
    (hlog : ∀ i < np2 oc.val + rc.val, locator_field.gx (sget er i) =
      locProd (erasedLow f oc.val (np2 oc.val) (np2 oc.val + rc.val) (2 ^ k)) i)
    (hcount : oc.val ≤ (receivedSet f oc.val (np2 oc.val) (np2 oc.val + rc.val)).card)
    (hval : ∀ i ∈ receivedSet f oc.val (np2 oc.val) (np2 oc.val + rc.val),
      gw e i = novEval a (np2 oc.val) i)
    (hpad : ∀ t, oc.val ≤ t → t < np2 oc.val → novEval a (np2 oc.val) t = 0) :
    rate.schedule.decode_low WInst RInst e oc rc er f cr ⦃ o => SameW e o ∧
      (∀ i < oc.val, flag f i = false → gw o i = novEval a (np2 oc.val) i) ∧
      (cr = true → ∀ i, np2 oc.val ≤ i → i < np2 oc.val + rc.val → flag f i = false →
        gw o i = novEval a (np2 oc.val) i) ⦄ := by
  unfold rate.schedule.decode_low
  have hle := le_np2 oc.val
  have h16 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  step as ⟨c, hc⟩
  rw [← hc] at hsup hsn hel hlog hcount hval hpad hle ⊢
  step as ⟨stop, hstop⟩
  rw [← hstop] at hsn hel hlog hcount hval ⊢
  generalize hE : erasedLow f oc.val c.val stop.val (2 ^ k) = E at hlog
  have hmem : ∀ i, i ∈ E ↔ i < 2 ^ k ∧
      ¬ (i < stop.val ∧ (flag f i = true ∨ (oc.val ≤ i ∧ i < c.val))) := by
    intro i
    rw [← hE]
    exact mem_erasedLow _ _ _ _ _ _
  have hEb : ∀ j ∈ E, j < 65536 := fun j hj => by
    have := ((hmem j).mp hj).1
    omega
  step with decode_domain.spec e er f oc c stop k a hg hk hn hle (by omega) (by omega) hsn hel
    (by rw [hE]; exact hlog) hcount hval hpad as ⟨w1, hs1, hv1⟩
  rw [hE] at hv1
  have hrev : ∀ i < stop.val, flag f i = false → (i < oc.val ∨ c.val ≤ i) →
      transform.gx (65535 - sget er i) * gw w1 i = novEval a c.val i := by
    intro i hi hfl hpos
    have hiE : i ∈ E := (hmem i).mpr ⟨by omega, fun h => by
      rcases h.2 with h | h
      · rw [hfl] at h
        exact absurd h (by decide)
      · omega⟩
    rw [hv1 i hi hiE]
    exact reveal_value _ (sget_lt er i) _ _ (hlog i hi) (locProd_ne_zero E hEb i (by omega))
  step with reveal_missing_loop.spec w1 er f oc 0#usize (hs1.good hg) (by rw [hs1.1]; omega)
    (by omega) as ⟨w2, hs2, hr2, hf2⟩
  have hs12 := hs1.trans hs2
  have horig : ∀ i < oc.val, flag f i = false → gw w2 i = novEval a c.val i := by
    intro i hi hfl
    rw [hr2 i (by simp) hi]
    simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    exact hrev i (by omega) hfl (Or.inl hi)
  split
  · step with reveal_missing_loop.spec w2 er f stop c (hs12.good hg) (by rw [hs12.1]; omega)
      hel as ⟨w3, hs3, hr3, hf3⟩
    refine ⟨hs12.trans hs3, ?_, ?_⟩
    · intro i hi hfl
      rw [hf3 i (Or.inl (by omega))]
      exact horig i hi hfl
    · intro _ i hi1 hi2 hfl
      rw [hr3 i hi1 hi2, hf2 i (Or.inr (by omega))]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact hrev i hi2 hfl (Or.inr hi1)
  · rename_i hcr
    step*

/-! ## The reference definitions -/

/-- The transform size that `low_size` accepts. -/
theorem low_size.spec (rc c size : Std.Usize) (hb : c.val + rc.val ≤ 65536) :
    formal.environment.model.reference.low_size rc c size ⦃ b => b = true →
      ∃ k, k ≤ 16 ∧ size.val = 2 ^ k ∧ c.val + rc.val ≤ size.val ⦄ := by
  unfold formal.environment.model.reference.low_size
  step as ⟨stop, hstop⟩
  step as ⟨b, hb1⟩
  split
  · split
    · step as ⟨i, hi⟩
      intro hd
      have hpow : (size.val).isPowerOfTwo := by rwa [← hb1]
      obtain ⟨k, hk⟩ := pow_two_exists _ hpow
      have h1 : stop.val ≤ size.val := by scalar_tac
      have h2 : i.val < stop.val := by simpa using hd
      refine ⟨k, ?_, hk, by omega⟩
      have h3 : 2 ^ k < 2 ^ 17 := by omega
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp h3
      omega
    · step*
  · step*

theorem receivedSet_succ (f : formal.environment.model.rate.Flags) (oc c i : Nat) :
    receivedSet f oc c (i + 1) =
      if (i < oc ∨ c ≤ i) ∧ flag f i = true then insert i (receivedSet f oc c i)
      else receivedSet f oc c i := by
  unfold receivedSet
  rw [range_add_one, filter_insert]

theorem not_mem_receivedSet (f : formal.environment.model.rate.Flags) (oc c i : Nat) :
    i ∉ receivedSet f oc c i := by
  simp [receivedSet]

theorem received_count_low_loop.spec (f : formal.environment.model.rate.Flags) (oc c stop count i : Std.Usize)
    (hi : i.val ≤ stop.val) (hcount : count.val = (receivedSet f oc.val c.val i.val).card)
    (hci : count.val ≤ i.val) :
    formal.environment.model.reference.received_count_low_loop f oc c stop count i ⦃ r =>
      r.val = (receivedSet f oc.val c.val stop.val).card ⦄ := by
  unfold formal.environment.model.reference.received_count_low_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have hyes : (i.val < oc.val ∨ c.val ≤ i.val) → flag f i.val = true →
        (do
          let count1 ← count + 1#usize
          let i1 ← i + 1#usize
          formal.environment.model.reference.received_count_low_loop f oc c stop count1 i1) ⦃ r =>
          r.val = (receivedSet f oc.val c.val stop.val).card ⦄ := by
      intro hpos hfl
      step as ⟨count1, hc1⟩
      step as ⟨i1, hi1⟩
      exact received_count_low_loop.spec f oc c stop count1 i1 (by omega) (by
        rw [hi1, receivedSet_succ, ifp ⟨hpos, hfl⟩,
          card_insert_of_notMem (not_mem_receivedSet _ _ _ _), hc1, hcount]) (by omega)
    have hno : ¬ ((i.val < oc.val ∨ c.val ≤ i.val) ∧ flag f i.val = true) →
        (do
          let i1 ← i + 1#usize
          formal.environment.model.reference.received_count_low_loop f oc c stop count i1) ⦃ r =>
          r.val = (receivedSet f oc.val c.val stop.val).card ⦄ := by
      intro hneg
      step as ⟨i1, hi1⟩
      exact received_count_low_loop.spec f oc c stop count i1 (by omega) (by
        rw [hi1, receivedSet_succ, ifn hneg, hcount]) (by omega)
    split
    · have h1 : i.val < oc.val := by scalar_tac
      step with received.spec f i as ⟨b, hb⟩
      split
      · exact hyes (Or.inl h1) (by rwa [← hb])
      · have hfl : ¬ flag f i.val = true := by rwa [← hb]
        simp only [Std.bind_ok]
        exact hno (fun h => hfl h.2)
    · have h1 : ¬ i.val < oc.val := by scalar_tac
      split
      · have h2 : c.val ≤ i.val := by scalar_tac
        step with received.spec f i as ⟨b, hb⟩
        split
        · exact hyes (Or.inr h2) (by rwa [← hb])
        · have hfl : ¬ flag f i.val = true := by rwa [← hb]
          simp only [Std.bind_ok]
          exact hno (fun h => hfl h.2)
      · have h2 : ¬ c.val ≤ i.val := by scalar_tac
        simp only [Std.bind_ok]
        exact hno (fun h => by omega)
  · have hge : i.val = stop.val := by scalar_tac
    step*
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- `received_count_low` counts the received shard positions. -/
theorem received_count_low.spec (f : formal.environment.model.rate.Flags) (oc rc c : Std.Usize)
    (hb : c.val + rc.val ≤ 65536) :
    formal.environment.model.reference.received_count_low f oc rc c ⦃ r =>
      r.val = (receivedSet f oc.val c.val (c.val + rc.val)).card ⦄ := by
  unfold formal.environment.model.reference.received_count_low
  step as ⟨stop, hstop⟩
  rw [← hstop]
  exact received_count_low_loop.spec f oc c stop 0#usize 0#usize (by simp) (by simp [receivedSet])
    (by simp)

/-! ## The harness -/

theorem place_received_low_loop.spec (shards : alloc.vec.Vec Std.U16)
    (originals recovery : Slice Std.U16) (f : formal.environment.model.rate.Flags)
    (oc c stop i : Std.Usize) (ho : oc.val ≤ originals.val.length)
    (hr : stop.val ≤ c.val + recovery.val.length) (hs : stop.val ≤ shards.val.length) :
    formal.environment.harness.place_received_low_loop shards originals recovery f oc c stop i ⦃ r =>
      r.val.length = shards.val.length ∧ (∀ p < i.val, gv r p = gv shards p) ∧
      ∀ p, i.val ≤ p → p < stop.val → flag f p = true →
        (p < oc.val → gv r p = gs originals p) ∧
        (¬ p < oc.val → c.val ≤ p → gv r p = gs recovery (p - c.val)) ⦄ := by
  unfold formal.environment.harness.place_received_low_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have hcont : ∀ shards1 : alloc.vec.Vec Std.U16,
        shards1.val.length = shards.val.length →
        (∀ p, p ≠ i.val → gv shards1 p = gv shards p) →
        (flag f i.val = true → (i.val < oc.val → gv shards1 i.val = gs originals i.val) ∧
          (¬ i.val < oc.val → c.val ≤ i.val →
            gv shards1 i.val = gs recovery (i.val - c.val))) →
        (do
          let i1 ← i + 1#usize
          formal.environment.harness.place_received_low_loop shards1 originals recovery f oc c stop
            i1) ⦃ r =>
          r.val.length = shards.val.length ∧ (∀ p < i.val, gv r p = gv shards p) ∧
          ∀ p, i.val ≤ p → p < stop.val → flag f p = true →
            (p < oc.val → gv r p = gs originals p) ∧
            (¬ p < oc.val → c.val ≤ p → gv r p = gs recovery (p - c.val)) ⦄ := by
      intro shards1 hl1 hf1 hv1
      step as ⟨i1, hi1⟩
      step with place_received_low_loop.spec shards1 originals recovery f oc c stop i1 ho hr
        (by rw [hl1]; exact hs) as ⟨r, hrl, hrf, hrv⟩
      refine ⟨by rw [hrl, hl1], ?_, ?_⟩
      · intro p hp
        rw [hrf p (by omega), hf1 p (by omega)]
      · intro p hp1 hp2 hfl
        by_cases hpi : p = i.val
        · rw [hpi, hrf i.val (by omega)]
          exact hv1 (by rw [← hpi]; exact hfl)
        · exact hrv p (by omega) hp2 hfl
    step with received.spec f i as ⟨b, hb⟩
    split
    · split
      · have h1 : i.val < oc.val := by scalar_tac
        step as ⟨value, hvalue⟩
        step as ⟨x, hx1, hx2⟩
        obtain ⟨x1, back⟩ := x
        dsimp only at hx2
        subst hx2
        show (do
          let shards1 ← Result.ok (shards.set i value)
          let i1 ← i + 1#usize
          formal.environment.harness.place_received_low_loop shards1 originals recovery f oc c stop
            i1) ⦃ _ ⦄
        simp only [Std.bind_ok]
        refine hcont (shards.set i value) (by simp) (fun p hp => gv_set_ne _ _ _ _ hp)
          (fun _ => ⟨fun _ => ?_, fun h => absurd h1 h⟩)
        rw [gv_set_eq _ _ _ (by omega), hvalue, gs_index _ _ (by omega)]
      · have h1 : ¬ i.val < oc.val := by scalar_tac
        split
        · have h2 : c.val ≤ i.val := by scalar_tac
          step as ⟨i1, hi1⟩
          step as ⟨value, hvalue⟩
          step as ⟨x, hx1, hx2⟩
          obtain ⟨x1, back⟩ := x
          dsimp only at hx2
          subst hx2
          show (do
            let shards1 ← Result.ok (shards.set i value)
            let i1 ← i + 1#usize
            formal.environment.harness.place_received_low_loop shards1 originals recovery f oc c stop
              i1) ⦃ _ ⦄
          simp only [Std.bind_ok]
          refine hcont (shards.set i value) (by simp) (fun p hp => gv_set_ne _ _ _ _ hp) (fun _ =>
            ⟨fun h => absurd h h1, fun _ _ => ?_⟩)
          rw [gv_set_eq _ _ _ (by omega), hvalue, gs_index _ _ (by omega), hi1]
        · have h2 : ¬ c.val ≤ i.val := by scalar_tac
          simp only [Std.bind_ok]
          exact hcont shards rfl (fun _ _ => rfl) (fun _ => ⟨fun h => absurd h h1,
            fun _ h => absurd h h2⟩)
    · have hfl : ¬ flag f i.val = true := by rwa [← hb]
      simp only [Std.bind_ok]
      exact hcont shards rfl (fun _ _ => rfl) (fun h => absurd h hfl)
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    exact ⟨fun _ _ => trivial, fun p h1 h2 => by omega⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The harness computes the logarithms of the erasure locator by either path. -/
theorem erasures_low.spec (oc rc c size : Std.Usize) (f : formal.environment.model.rate.Flags)
    (t : formal.environment.harness.Tables) (k : Nat) (ht : TableSpec t.exp t.log) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (hc : c.val = np2 oc.val) (hoc : oc.val ≤ 65536)
    (hend : c.val + rc.val ≤ 2 ^ k) :
    formal.environment.harness.erasures_low oc rc c size f t ⦃ r =>
      c.val + rc.val ≤ r.val.length ∧ ∀ i < c.val + rc.val,
        locator_field.gx (sget r.deref i) =
          locProd (erasedLow f oc.val c.val (c.val + rc.val) (2 ^ k)) i ⦄ := by
  unfold formal.environment.harness.erasures_low
  simp only [rate.schedule.DIRECT_EVALUATION_LIMIT]
  have h16 : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  step as ⟨stop, hstop⟩
  split
  · have h32 : stop.val ≤ 32 := by scalar_tac
    step as ⟨er, hv, hlen⟩
    simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
    have hsl : er.slice.val.length = stop.val := by
      rw [← hlen]
      rfl
    step with low_locator.locator_direct.spec k er.slice oc f t.exp t.log ht hk hoc (by omega)
      (by omega) as ⟨s1, hl1, hv1⟩
    rw [hsl] at hl1 hv1
    rw [fwht.deref_eq]
    refine ⟨by show c.val + rc.val ≤ s1.val.length; omega, fun i hi => ?_⟩
    have := hv1 i (by omega)
    rw [hstop, ← hc] at this
    exact this
  · have h32 : 32 < stop.val := by scalar_tac
    step with fwht.log_walsh.spec k size t hk hsize as ⟨kernel, hkl, hkz⟩
    step as ⟨er, hv, hlen⟩
    simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
    have hsl : er.slice.val.length = 2 ^ k := by
      rw [← hsize, ← hlen]
      rfl
    step with low_locator.locator_low.spec k er.slice kernel.deref oc rc f t.exp t.log ht hk hoc
      hsl (by
        intro j hj
        show ((er.val)[j]!).val = 0
        rw [hv]
        simp [hsize, hj]) (by rw [fwht.deref_eq]; exact hkl)
      (by intro j hj; rw [fwht.deref_eq]; exact hkz j hj) (by omega) as ⟨s1, hl1, hv1⟩
    rw [fwht.deref_eq]
    refine ⟨by show c.val + rc.val ≤ s1.val.length; omega, fun i hi => ?_⟩
    have := hv1 i (by omega)
    rw [← hc] at this
    exact this

/-- The harness puts the received shards where the decoder expects them. -/
theorem place_received_low.spec (shards : alloc.vec.Vec Std.U16)
    (originals recovery : Slice Std.U16) (f : formal.environment.model.rate.Flags) (oc rc c : Std.Usize)
    (ho : oc.val ≤ originals.val.length)
    (hr : rc.val ≤ recovery.val.length) (hs : c.val + rc.val ≤ shards.val.length) :
    formal.environment.harness.place_received_low shards originals recovery f oc rc c ⦃ r =>
      r.val.length = shards.val.length ∧
      ∀ p < c.val + rc.val, flag f p = true →
        (p < oc.val → gv r p = gs originals p) ∧
        (¬ p < oc.val → c.val ≤ p → gv r p = gs recovery (p - c.val)) ⦄ := by
  unfold formal.environment.harness.place_received_low
  step as ⟨stop, hstop⟩
  step with place_received_low_loop.spec shards originals recovery f oc c stop 0#usize ho
    (by omega) (by omega) as ⟨r, hl, _, hv⟩
  exact ⟨hl, fun p hp hfl => hv p (by simp) (by omega) hfl⟩

/-! ## The claim -/

theorem decode_low_restores_erasures_true (input : formal.claims.inputs.DecodeLowRestoresErasures) :
    formal.claims.decode_low_restores_erasures input = RustM.ok true := by
  obtain ⟨work, oc, rc, c, size, received, shards, cr, i⟩ := input
  apply ok_true
  unfold formal.claims.decode_low_restores_erasures
  simp only [clone.bind_vec_clone_u16, clone.bind_vec_clone_bool]
  step with low_chunk.spec as ⟨b, hb⟩
  split
  · obtain ⟨hoc, hrc, hc, hsup⟩ := hb (by assumption)
    step with low_size.spec rc c size hsup as ⟨b1, hb1⟩
    split
    · obtain ⟨k, hk, hsize, hend⟩ := hb1 (by assumption)
      step with low_encoder_work_count.spec rc c (by rw [hc]; exact np2_pos _) (by omega)
        as ⟨n, Q, hn, hQ1, hQ2⟩
      split
      · have hlenw : work.val.length = Q * c.val := by
          rw [← hn]
          have h : work.len = n := by assumption
          rw [← h]
          simp
        simp only [Std.bind_ok]
        split
        · have hlens : shards.val.length = 2 ^ k := by
            have h : decide (shards.len = size) = true := by assumption
            simp only [decide_eq_true_eq] at h
            rw [← hsize, ← h]
            simp
          have hcQ : c.val ≤ Q * c.val := Nat.le_mul_of_pos_left _ (by
            rcases Nat.eq_zero_or_pos Q with h | h
            · subst h; omega
            · exact h)
          have hle := le_np2 oc.val
          have h0 : (0#usize).val = 0 := rfl
          step with received_count_low.spec { data := received } oc rc c hsup as ⟨count, hcount⟩
          split
          · step*
          · have hcnt : oc.val ≤ count.val := by scalar_tac
            step with low.received.spec { data := received } i as ⟨bi, hbi⟩
            split
            · step*
            · have hfl : flag { data := received } i.val = false := by
                rw [← hbi]
                simpa using (by assumption : ¬ bi = true)
              step as ⟨tables, htab⟩
              step as ⟨skew, hsk⟩
              step with copy_block_loop.spec work.deref 0#usize oc (alloc.vec.Vec.new Std.U16)
                0#usize (by simp) (by rw [deref_val, h0]; omega) (by simp)
                (by intro j hj; simp at hj) as ⟨originals, hol, hov⟩
              simp only [Nat.zero_add] at hov
              step with encode_low.spec
                { elements := { data := work, exp := tables.exp, log := tables.log }, skew := skew }
                oc rc Q ⟨htab, hsk⟩ hrc (by rw [← hc]; exact hsup) (by rw [← hc]; exact hQ1)
                (by rw [← hc]; exact hQ2)
                (by rw [← hc]; show Q * c.val ≤ work.val.length; omega)
                as ⟨ew, hse, a, ha, hva⟩
              rw [← hc] at ha hva
              have hlew : ew.elements.data.val.length = work.val.length := hse.1
              step with place_received_low.spec shards originals.deref ew.elements.data.deref
                { data := received } oc rc c (by rw [deref_val, hol])
                (by rw [deref_val, hlew]; omega) (by omega) as ⟨shards1, hsl1, hsv1⟩
              step with erasures_low.spec oc rc c size { data := received } tables k htab hk
                hsize hc (by omega) (by omega) as ⟨er, herl, herv⟩
              step with decode_low.spec
                { elements := { data := shards1, exp := tables.exp, log := tables.log },
                  skew := skew }
                oc rc er.deref { data := received } cr k a ⟨htab, hsk⟩ hk
                (by show shards1.val.length = 2 ^ k; omega) (by rw [← hc]; exact hsup)
                (by rw [← hc]; omega) (by rw [← hc, deref_val]; exact herl)
                (by rw [← hc]; exact herv) (by rw [← hc, ← hcount]; exact hcnt) (by
                  rw [← hc]
                  intro p hp
                  obtain ⟨hp1, hp2, hp3⟩ := (mem_receivedSet _ _ _ _ _).mp hp
                  show gv shards1 p = _
                  rcases hp2 with h | h
                  · rw [(hsv1 p hp1 hp3).1 h, gs_deref, hov p h, gs_deref, ha p (by omega),
                      ifp h]
                    rfl
                  · rw [(hsv1 p hp1 hp3).2 (by omega) h, gs_deref]
                    show gw ew (p - c.val) = _
                    rw [hva (p - c.val) (by omega), Nat.add_sub_cancel' h]) (by
                  rw [← hc]
                  intro t h1 h2
                  rw [ha t h2, ifn (by omega)]) as ⟨ew1, hs1, horig, hrec⟩
              rw [← hc] at horig hrec
              have hl1 : ew1.elements.data.val.length = 2 ^ k := by
                rw [hs1.1]
                show shards1.val.length = 2 ^ k
                omega
              split
              · have hio : i.val < oc.val := by scalar_tac
                step as ⟨i1, hi1⟩
                step as ⟨i2, hi2⟩
                simp only [decide_eq_true_eq]
                apply UScalar.eq_of_val_eq
                apply w_inj _ _ (by scalar_tac) (by scalar_tac)
                rw [hi1, hi2, gv_index _ _ (by omega), gv_index _ _ (by omega)]
                show gw ew1 i.val = _
                rw [horig i.val hio hfl, ha i.val (by omega), ifp hio, hov i.val hio, gs_deref]
                rfl
              · have hio : ¬ i.val < oc.val := by scalar_tac
                split
                · step*
                · have hic : c.val ≤ i.val := by scalar_tac
                  step as ⟨stop, hstop⟩
                  split
                  · step*
                  · have his : i.val < c.val + rc.val := by scalar_tac
                    split
                    · rename_i hcr
                      step as ⟨i2, hi2⟩
                      step as ⟨i3, hi3⟩
                      step as ⟨i4, hi4⟩
                      simp only [decide_eq_true_eq]
                      apply UScalar.eq_of_val_eq
                      apply w_inj _ _ (by scalar_tac) (by scalar_tac)
                      rw [hi2, hi4, gv_index _ _ (by omega), gv_index _ _ (by omega)]
                      show gw ew1 i.val = gw ew i3.val
                      rw [hrec hcr i.val hic his hfl, hi3, hva (i.val - c.val) (by omega),
                        Nat.add_sub_cancel' hic]
                    · step*
        · step*
      · step*
    · step*
  · step*

end
end
end commonware_verification_reed_solomon.low_decode
