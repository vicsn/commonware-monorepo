module
public import CommonwareReedSolomon.EncodeHigh

/-! # The high-rate decoder

Production's `decode_high` (`rate/schedule.rs`), run on shards of one field element each with
the erasure locator of `formal::environment::model::rate::locator_high`, restores every erased value of the
codeword polynomial when the erased points are at most a chunk: `decode_high.spec`. The claim
`decode_high_restores_erasures` follows from it and `encode_high.spec`. Checked; nothing here
is trusted. -/

namespace commonware_verification_reed_solomon.high_decode
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
open commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.erasure_locator
open commonware_verification_reed_solomon.high_codeword
open commonware_verification_reed_solomon.transform_claims
open commonware_verification_reed_solomon.high_encode
open commonware_verification_reed_solomon.walsh commonware_verification_reed_solomon.locator
open commonware_verification_reed_solomon.locator_field
open commonware_verification_reed_solomon.fwht
open formal.environment.model.rate.Flags.Insts
open Finset
@[expose] public section
noncomputable section

/-! ## The received flags -/

/-- The received flags of the element model. -/
abbrev Flags := formal.environment.model.rate.Flags

/-- How the schedules read the flags. -/
abbrev FInst :=
  formal.environment.model.rate.Flags.Insts.Commonware_verification_reed_solomonRateScheduleReceived

/-- Whether position `p` holds a received shard. -/
def recv (fl : Flags) (p : Nat) : Bool := decide (p < fl.data.val.length) && fl.data.val[p]!

theorem received.spec (fl : Flags) (i : Std.Usize) :
    FInst.received fl i ⦃ b => b = recv fl i.val ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleReceived.received
    fl i ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleReceived.received
  dsimp only
  split
  · have hlt : i.val < fl.data.val.length := by scalar_tac
    step as ⟨b, hb⟩
    simp [recv, hlt, hb]
  · have hge : ¬ i.val < fl.data.val.length := by scalar_tac
    simp [recv, hge]

/-- The erased positions of the high-rate decoding domain: missing shards and the padding
between the recovery shards and the chunk size. -/
def Er (fl : Flags) (O R c : Nat) : Finset Nat :=
  (range (c + O)).filter (fun p => recv fl p = false ∨ (R ≤ p ∧ p < c))

/-- The positions that hold a received shard. -/
def Kn (fl : Flags) (O R c : Nat) : Finset Nat :=
  (range (c + O)).filter (fun p => (p < R ∨ c ≤ p) ∧ recv fl p = true)

theorem card_Er (fl : Flags) (O R c : Nat) : (Er fl O R c).card + (Kn fl O R c).card = c + O := by
  have h := card_filter_add_card_filter_not (s := range (c + O))
    (fun p => recv fl p = false ∨ (R ≤ p ∧ p < c))
  rw [card_range] at h
  rw [← h]
  unfold Er Kn
  congr 2
  apply filter_congr
  intro p _
  by_cases hr : recv fl p = false
  · simp [hr]
  · have hr' : recv fl p = true := by simpa using hr
    simp only [hr', Bool.true_eq_false, false_or, not_and, not_lt, and_true]
    omega

/-! ## The erasure locator -/

theorem mark_missing_loop.spec (er : Slice Std.U16) (fl : Flags) (stop i : Std.Usize)
    (hstop : stop.val ≤ er.val.length) :
    rate.schedule.mark_missing_loop FInst er fl stop i ⦃ r =>
      r.val.length = er.val.length ∧ ∀ j, sget r j =
        if i.val ≤ j ∧ j < stop.val ∧ recv fl j = false then 1 else sget er j ⦄ := by
  unfold rate.schedule.mark_missing_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step with received.spec fl i as ⟨b, hb⟩
    split
    · rename_i hbt
      simp only [Std.bind_ok]
      step as ⟨i1, hi1⟩
      step with mark_missing_loop.spec er fl stop i1 hstop as ⟨r, hl, hv⟩
      refine ⟨hl, fun j => ?_⟩
      rw [hv j]
      by_cases hj : j = i.val
      · subst hj
        rw [ifn (fun h => by omega),
          ifn (fun h => by rw [← hb, hbt] at h; exact absurd h.2.2 (by decide))]
      · have e : (i1.val ≤ j ∧ j < stop.val ∧ recv fl j = false) ↔
            (i.val ≤ j ∧ j < stop.val ∧ recv fl j = false) := by
          constructor <;> rintro ⟨a, b', c⟩ <;> exact ⟨by omega, b', c⟩
        simp only [e]
    · rename_i hbf
      have hbf' : recv fl i.val = false := by rw [← hb]; simpa using hbf
      step as ⟨er1, her1⟩
      step as ⟨i1, hi1⟩
      step with mark_missing_loop.spec er1 fl stop i1 (by rw [her1]; simp; exact hstop)
        as ⟨r, hl, hv⟩
      refine ⟨by rw [hl, her1]; simp, fun j => ?_⟩
      rw [hv j, her1, sget_set _ _ _ _ (by omega)]
      by_cases hj : j = i.val
      · subst hj
        rw [ifn (fun h => by omega), ifp rfl, ifp ⟨le_refl _, hlt, hbf'⟩]
        rfl
      · have e : (i1.val ≤ j ∧ j < stop.val ∧ recv fl j = false) ↔
            (i.val ≤ j ∧ j < stop.val ∧ recv fl j = false) := by
          constructor <;> rintro ⟨a, b', c⟩ <;> exact ⟨by omega, b', c⟩
        simp only [e, ifn hj]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    intro j
    rw [ifn (fun h => by omega)]
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem fill_ones_loop.spec (er : Slice Std.U16) (stop i : Std.Usize)
    (hstop : stop.val ≤ er.val.length) :
    rate.schedule.fill_ones_loop er stop i ⦃ r =>
      r.val.length = er.val.length ∧ ∀ j, sget r j =
        if i.val ≤ j ∧ j < stop.val then 1 else sget er j ⦄ := by
  unfold rate.schedule.fill_ones_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨er1, her1⟩
    step as ⟨i1, hi1⟩
    step with fill_ones_loop.spec er1 stop i1 (by rw [her1]; simp; exact hstop) as ⟨r, hl, hv⟩
    refine ⟨by rw [hl, her1]; simp, fun j => ?_⟩
    rw [hv j, her1, sget_set _ _ _ _ (by omega)]
    by_cases hj : j = i.val
    · subst hj
      rw [ifn (fun h => by omega), ifp rfl, ifp (by omega)]
      rfl
    · by_cases hc : i.val ≤ j ∧ j < stop.val
      · rw [ifp (by omega), ifp hc]
      · rw [ifn (by omega), ifn hj, ifn hc]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    intro j
    rw [ifn (fun h => by omega)]
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

theorem indicator_high.spec (er : Slice Std.U16) (O R : Std.Usize) (fl : Flags) (mu : Nat)
    (hch : Chunk O.val R.val (2 ^ mu) mu) (hlen : 2 ^ mu + O.val ≤ er.val.length)
    (hz : ∀ j, sget er j = 0) :
    rate.schedule.indicator_high FInst er O R fl ⦃ res =>
      res.1.val = 2 ^ mu + O.val ∧ res.2.val.length = er.val.length ∧
      ∀ j, sget res.2 j = if j ∈ Er fl O.val R.val (2 ^ mu) then 1 else 0 ⦄ := by
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hch
  unfold rate.schedule.indicator_high
  step with next_power_of_two.spec R mu hR1 hR2
    (Chunk.mu_le ⟨hO, hR, rfl, hR1, hR2, hO2⟩) as ⟨cs, hcs⟩
  step as ⟨e, he⟩
  step with mark_missing_loop.spec er fl R 0#usize (by omega) as ⟨er1, hl1, hv1⟩
  step with fill_ones_loop.spec er1 cs R (by omega) as ⟨er2, hl2, hv2⟩
  step with mark_missing_loop.spec er2 fl e cs (by omega) as ⟨er3, hl3, hv3⟩
  refine ⟨by omega, by omega, fun j => ?_⟩
  rw [hv3 j, hv2 j, hv1 j, hz j]
  simp only [Er, mem_filter, mem_range]
  by_cases hr : recv fl j = false
  · simp only [hr, true_or, and_true]
    split_ifs <;> first | rfl | omega
  · have hr' : recv fl j = true := by simpa using hr
    simp only [hr', Bool.true_eq_false, and_false, false_or, ↓reduceIte]
    split_ifs <;> first | rfl | omega

theorem sget_zero_of_ge (s : Slice Std.U16) (j : Nat) (h : s.val.length ≤ j) : sget s j = 0 := by
  unfold sget
  simp [h]

/-- The erasure locator of the high-rate decoder: at every position the logarithms of the
differences to the erased positions, summed modulo 65535. -/
theorem locator_high.spec (er : Slice Std.U16) (O R : Std.Usize) (fl : Flags)
    (kernel : Slice Std.U16) (k mu : Nat) (log : Table) (hk : k ≤ 16)
    (hch : Chunk O.val R.val (2 ^ mu) mu) (hL : er.val.length = 2 ^ k)
    (hend : 2 ^ mu + O.val ≤ 2 ^ k) (hz : ∀ j, sget er j = 0)
    (hKl : kernel.val.length = 2 ^ k)
    (hK : ∀ j < 2 ^ k, zf kernel j = 2 ^ (16 - k) * wht k (logZ log) j) :
    formal.environment.model.rate.locator_high er O R fl kernel ⦃ r => r.val.length = 2 ^ k ∧
      ∀ i < 2 ^ k, zf r i =
        ∑ j ∈ (Er fl O.val R.val (2 ^ mu)).erase i, logZ log (i ^^^ j) ⦄ := by
  unfold formal.environment.model.rate.locator_high
  step with indicator_high.spec er O R fl mu hch (by omega) hz as ⟨e, er1, he, hl, hv⟩
  step with convolve.spec k er1 kernel e hk (by omega) hKl (by omega) as ⟨r, hrl, hrz⟩
  refine ⟨hrl, fun i hi => ?_⟩
  rw [hrz i hi]
  apply convolve_indicator k e.val hk (logZ log) _ _ (logZ_zero log) hK
    (Er fl O.val R.val (2 ^ mu)) _ _ i hi
  · intro j hj
    simp only [Er, mem_filter, mem_range] at hj
    omega
  · intro j hj
    show ((sget er1 j : Nat) : Z) = _
    rw [hv j]
    split <;> simp

/-! ## Counting and placing the received shards -/

theorem cnt_succ (fl : Flags) (R c i : Nat) :
    ((range (i + 1)).filter (fun p => (p < R ∨ c ≤ p) ∧ recv fl p = true)).card =
      ((range i).filter (fun p => (p < R ∨ c ≤ p) ∧ recv fl p = true)).card +
        if (i < R ∨ c ≤ i) ∧ recv fl i = true then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem received_count_high_loop.spec (fl : Flags) (R c stop count i : Std.Usize)
    (hi : i.val ≤ stop.val) (hstop : stop.val ≤ 65536)
    (hinv : count.val =
      ((range i.val).filter (fun p => (p < R.val ∨ c.val ≤ p) ∧ recv fl p = true)).card) :
    formal.environment.model.reference.received_count_high_loop fl R c stop count i ⦃ r => r.val =
      ((range stop.val).filter (fun p => (p < R.val ∨ c.val ≤ p) ∧ recv fl p = true)).card ⦄ := by
  unfold formal.environment.model.reference.received_count_high_loop
  have hci : count.val ≤ i.val := by
    rw [hinv]
    exact (card_filter_le _ _).trans (by rw [card_range])
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have tail : ∀ count1 : Std.Usize,
        count1.val = count.val +
          (if (i.val < R.val ∨ c.val ≤ i.val) ∧ recv fl i.val = true then 1 else 0) →
        (do
          let i1 ← i + 1#usize
          formal.environment.model.reference.received_count_high_loop fl R c stop count1 i1) ⦃ r => r.val =
            ((range stop.val).filter
              (fun p => (p < R.val ∨ c.val ≤ p) ∧ recv fl p = true)).card ⦄ := by
      intro count1 h1
      step as ⟨i1, hi1⟩
      exact received_count_high_loop.spec fl R c stop count1 i1 (by omega) hstop (by
        rw [hi1, cnt_succ, ← hinv, h1])
    split
    · have hR : i.val < R.val := by scalar_tac
      step with received.spec fl i as ⟨b, hb⟩
      split
      · rename_i hbt
        step as ⟨c1, hc1⟩
        exact tail c1 (by rw [hc1, ifp ⟨Or.inl hR, by rw [← hb]; exact hbt⟩])
      · rename_i hbf
        simp only [Std.bind_ok]
        exact tail count (by rw [ifn (fun h => hbf (by rw [hb]; exact h.2))]; rfl)
    · have hR : ¬ i.val < R.val := by scalar_tac
      split
      · have hc : c.val ≤ i.val := by scalar_tac
        step with received.spec fl i as ⟨b, hb⟩
        split
        · rename_i hbt
          step as ⟨c1, hc1⟩
          exact tail c1 (by rw [hc1, ifp ⟨Or.inr hc, by rw [← hb]; exact hbt⟩])
        · rename_i hbf
          simp only [Std.bind_ok]
          exact tail count (by rw [ifn (fun h => hbf (by rw [hb]; exact h.2))]; rfl)
      · have hc : ¬ c.val ≤ i.val := by scalar_tac
        simp only [Std.bind_ok]
        exact tail count (by rw [ifn (fun h => by omega)]; rfl)
  · have he : i.val = stop.val := by scalar_tac
    step*
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem received_count_high.spec (fl : Flags) (O R c : Std.Usize) (h : c.val + O.val ≤ 65536) :
    formal.environment.model.reference.received_count_high fl O R c ⦃ r =>
      r.val = (Kn fl O.val R.val c.val).card ⦄ := by
  unfold formal.environment.model.reference.received_count_high
  step as ⟨e, he⟩
  step with received_count_high_loop.spec fl R c e 0#usize 0#usize (by scalar_tac) (by omega)
    (by simp) as ⟨r, hr⟩
  rw [hr, he]
  rfl

theorem place_received_high_loop.spec (shards : alloc.vec.Vec Std.U16)
    (orig rcv : Slice Std.U16) (fl : Flags) (R c stop i : Std.Usize)
    (hR : R.val ≤ rcv.val.length) (hRc : R.val ≤ c.val)
    (hO : stop.val ≤ c.val + orig.val.length) (hs : stop.val ≤ shards.val.length) :
    formal.environment.harness.place_received_high_loop shards orig rcv fl R c stop i ⦃ r =>
      r.val.length = shards.val.length ∧ ∀ p, gv r p =
        if i.val ≤ p ∧ p < stop.val ∧ recv fl p = true ∧ p < R.val then gs rcv p
        else if i.val ≤ p ∧ p < stop.val ∧ recv fl p = true ∧ c.val ≤ p then gs orig (p - c.val)
        else gv shards p ⦄ := by
  unfold formal.environment.harness.place_received_high_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have tail : ∀ s1 : alloc.vec.Vec Std.U16, s1.val.length = shards.val.length →
        (∀ p, gv s1 p =
          if p = i.val ∧ recv fl i.val = true ∧ i.val < R.val then gs rcv i.val
          else if p = i.val ∧ recv fl i.val = true ∧ c.val ≤ i.val then gs orig (i.val - c.val)
          else gv shards p) →
        (do
          let i1 ← i + 1#usize
          formal.environment.harness.place_received_high_loop s1 orig rcv fl R c stop i1) ⦃ r =>
            r.val.length = shards.val.length ∧ ∀ p, gv r p =
              if i.val ≤ p ∧ p < stop.val ∧ recv fl p = true ∧ p < R.val then gs rcv p
              else if i.val ≤ p ∧ p < stop.val ∧ recv fl p = true ∧ c.val ≤ p
                then gs orig (p - c.val)
              else gv shards p ⦄ := by
      intro s1 hl1 hv1
      step as ⟨i1, hi1⟩
      step with place_received_high_loop.spec s1 orig rcv fl R c stop i1 hR hRc hO
        (by omega) as ⟨r, hl, hv⟩
      refine ⟨by omega, fun p => ?_⟩
      rw [hv p, hv1 p]
      by_cases hp : p = i.val
      · rw [hp]
        by_cases hr : recv fl i.val = true
        · simp only [hr, true_and]
          split_ifs <;> first | rfl | omega
        · have hr' : recv fl i.val = false := by simpa using hr
          simp only [hr', Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      · by_cases hr : recv fl p = true
        · simp only [hr, true_and, hp, false_and, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        · have hr' : recv fl p = false := by simpa using hr
          simp only [hr', Bool.false_eq_true, false_and, and_false, ↓reduceIte, hp]
    step with received.spec fl i as ⟨b, hb⟩
    split
    · rename_i hbt
      have hrt : recv fl i.val = true := by rw [← hb]; exact hbt
      split
      · have hiR : i.val < R.val := by scalar_tac
        step as ⟨value, hvalue⟩
        step as ⟨pr, hpr1, hpr2⟩
        obtain ⟨x0, back⟩ := pr
        subst hpr2
        show (do
          let shards1 ← Result.ok (shards.set i value)
          let i1 ← i + 1#usize
          formal.environment.harness.place_received_high_loop shards1 orig rcv fl R c stop i1) ⦃ _ ⦄
        simp only [Std.bind_ok]
        refine tail (shards.set i value) (by simp) (fun p => ?_)
        by_cases hp : p = i.val
        · rw [hp, ifp ⟨rfl, hrt, hiR⟩, gv_set_eq _ _ _ (by omega), hvalue,
            gs_index _ _ (by omega)]
        · rw [ifn (fun h => hp h.1), ifn (fun h => hp h.1), gv_set_ne _ _ _ _ hp]
      · have hiR : ¬ i.val < R.val := by scalar_tac
        split
        · have hic : c.val ≤ i.val := by scalar_tac
          step as ⟨i1, hi1⟩
          step as ⟨value, hvalue⟩
          step as ⟨pr, hpr1, hpr2⟩
          obtain ⟨x0, back⟩ := pr
          subst hpr2
          show (do
            let shards1 ← Result.ok (shards.set i value)
            let i1 ← i + 1#usize
            formal.environment.harness.place_received_high_loop shards1 orig rcv fl R c stop i1) ⦃ _ ⦄
          simp only [Std.bind_ok]
          refine tail (shards.set i value) (by simp) (fun p => ?_)
          by_cases hp : p = i.val
          · rw [hp, ifn (fun h => hiR h.2.2), ifp ⟨rfl, hrt, hic⟩, gv_set_eq _ _ _ (by omega),
              hvalue, gs_index _ _ (by omega), hi1]
          · rw [ifn (fun h => hp h.1), ifn (fun h => hp h.1), gv_set_ne _ _ _ _ hp]
        · have hic : ¬ c.val ≤ i.val := by scalar_tac
          simp only [Std.bind_ok]
          refine tail shards rfl (fun p => ?_)
          rw [ifn (fun h => hiR h.2.2), ifn (fun h => hic h.2.2)]
    · rename_i hbf
      simp only [Std.bind_ok]
      refine tail shards rfl (fun p => ?_)
      rw [ifn (fun h => hbf (by rw [hb]; exact h.2.1)),
        ifn (fun h => hbf (by rw [hb]; exact h.2.1))]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    intro p
    rw [ifn (fun h => by omega), ifn (fun h => by omega)]
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-! ## Scaling by the locator -/

theorem wv_of_wg {a b : Work} {k : Nat} (h : wg a k = wg b k) : wv a k = wv b k :=
  w_inj _ _ (wv_lt _ _) (wv_lt _ _) h

theorem wv_zero_of_wg {a : Work} {k : Nat} (h : wg a k = 0) : wv a k = 0 :=
  w_inj _ _ (wv_lt _ _) (by decide) (h.trans w_zero.symm)

theorem scale_received_loop.spec (wk : Work) (er : Slice Std.U16) (fl : Flags)
    (stop i : Std.Usize) (ht : Tabs wk) (hstop : stop.val ≤ wk.elements.data.val.length)
    (hstop' : stop.val ≤ er.val.length) :
    rate.schedule.scale_received_loop WInst FInst wk er fl stop i ⦃ r => WSame wk r ∧
      ∀ p, wv r p =
        if i.val ≤ p ∧ p < stop.val
          then (if recv fl p = true then fmul (wv wk p) (sget er p) else 0)
        else wv wk p ⦄ := by
  unfold rate.schedule.scale_received_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have tail : ∀ w1 : Work, WSame wk w1 →
        (∀ p, wv w1 p =
          if p = i.val then (if recv fl i.val = true then fmul (wv wk i.val) (sget er i.val) else 0)
          else wv wk p) →
        (do
          let i1 ← i + 1#usize
          rate.schedule.scale_received_loop WInst FInst w1 er fl stop i1) ⦃ r => WSame wk r ∧
            ∀ p, wv r p =
              if i.val ≤ p ∧ p < stop.val
                then (if recv fl p = true then fmul (wv wk p) (sget er p) else 0)
              else wv wk p ⦄ := by
      intro w1 hs1 hv1
      step as ⟨i1, hi1⟩
      step with scale_received_loop.spec w1 er fl stop i1 (hs1.tabs ht)
        (by rw [hs1.len]; exact hstop) hstop' as ⟨r, hsr, hv⟩
      refine ⟨hs1.trans hsr, fun p => ?_⟩
      rw [hv p]
      by_cases hp : p = i.val
      · have e1 : wv w1 p = if recv fl p = true then fmul (wv wk p) (sget er p) else 0 := by
          rw [hv1 p, hp]
          exact ifp rfl
        rw [ifn (show ¬ (i1.val ≤ p ∧ p < stop.val) by omega), e1,
          ifp (show i.val ≤ p ∧ p < stop.val by omega)]
      · have e1 : wv w1 p = wv wk p := by
          rw [hv1 p]
          exact ifn hp
        rw [e1]
        by_cases hc : i.val ≤ p ∧ p < stop.val
        · rw [ifp (show i1.val ≤ p ∧ p < stop.val by omega), ifp hc]
        · rw [ifn (show ¬ (i1.val ≤ p ∧ p < stop.val) by omega), ifn hc]
    step with received.spec fl i as ⟨b, hb⟩
    split
    · rename_i hbt
      have hrt : recv fl i.val = true := by rw [← hb]; exact hbt
      step as ⟨l, hl⟩
      step with mul.wspec wk i l ht (by omega) as ⟨w1, hs1, hm, hfr⟩
      refine tail w1 hs1 (fun p => ?_)
      by_cases hp : p = i.val
      · rw [hp, ifp rfl, ifp hrt, hm, hl, sget_index er i (by omega)]
      · rw [ifn hp]
        exact wv_of_wg (hfr p hp)
    · rename_i hbf
      have hrf : ¬ recv fl i.val = true := by rw [← hb]; exact hbf
      step with clear.spec wk i (by omega) as ⟨w1, hs1, hz, hfr⟩
      refine tail w1 hs1 (fun p => ?_)
      by_cases hp : p = i.val
      · rw [hp, ifp rfl, ifn hrf]
        exact wv_zero_of_wg hz
      · rw [ifn hp]
        exact wv_of_wg (hfr p hp)
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    exact ⟨WSame.refl _, fun p => by rw [ifn (fun h => by omega)]⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem reveal_missing_loop.spec (wk : Work) (er : Slice Std.U16) (fl : Flags)
    (stop i : Std.Usize) (ht : Tabs wk) (hstop : stop.val ≤ wk.elements.data.val.length)
    (hstop' : stop.val ≤ er.val.length) :
    rate.schedule.reveal_missing_loop WInst FInst wk er fl stop i ⦃ r => WSame wk r ∧
      ∀ p, wv r p =
        if i.val ≤ p ∧ p < stop.val ∧ recv fl p = false
          then fmul (wv wk p) (65535 - sget er p)
        else wv wk p ⦄ := by
  unfold rate.schedule.reveal_missing_loop
  simp only [engine.field.GF_MODULUS]
  split
  · have hlt : i.val < stop.val := by scalar_tac
    have tail : ∀ w1 : Work, WSame wk w1 →
        (∀ p, wv w1 p =
          if p = i.val ∧ recv fl i.val = false then fmul (wv wk i.val) (65535 - sget er i.val)
          else wv wk p) →
        (do
          let i1 ← i + 1#usize
          rate.schedule.reveal_missing_loop WInst FInst w1 er fl stop i1) ⦃ r => WSame wk r ∧
            ∀ p, wv r p =
              if i.val ≤ p ∧ p < stop.val ∧ recv fl p = false
                then fmul (wv wk p) (65535 - sget er p)
              else wv wk p ⦄ := by
      intro w1 hs1 hv1
      step as ⟨i1, hi1⟩
      step with reveal_missing_loop.spec w1 er fl stop i1 (hs1.tabs ht)
        (by rw [hs1.len]; exact hstop) hstop' as ⟨r, hsr, hv⟩
      refine ⟨hs1.trans hsr, fun p => ?_⟩
      rw [hv p]
      by_cases hp : p = i.val
      · have e1 : wv w1 p =
            if recv fl p = false then fmul (wv wk p) (65535 - sget er p) else wv wk p := by
          rw [hv1 p, hp]
          by_cases hr : recv fl i.val = false
          · rw [ifp (show i.val = i.val ∧ recv fl i.val = false from ⟨rfl, hr⟩), ifp hr]
          · rw [ifn (show ¬ (i.val = i.val ∧ recv fl i.val = false) from fun h => hr h.2),
              ifn hr]
        rw [ifn (show ¬ (i1.val ≤ p ∧ p < stop.val ∧ recv fl p = false) from
          fun h => by have := h.1; omega), e1]
        by_cases hr : recv fl p = false
        · rw [ifp hr, ifp (show i.val ≤ p ∧ p < stop.val ∧ recv fl p = false from
            ⟨by omega, by omega, hr⟩)]
        · rw [ifn hr, ifn (show ¬ (i.val ≤ p ∧ p < stop.val ∧ recv fl p = false) from
            fun h => hr h.2.2)]
      · have e1 : wv w1 p = wv wk p := by
          rw [hv1 p]
          exact ifn (fun h => hp h.1)
        rw [e1]
        by_cases hc : i.val ≤ p ∧ p < stop.val ∧ recv fl p = false
        · rw [ifp (show i1.val ≤ p ∧ p < stop.val ∧ recv fl p = false from
            ⟨by omega, hc.2.1, hc.2.2⟩), ifp hc]
        · rw [ifn (show ¬ (i1.val ≤ p ∧ p < stop.val ∧ recv fl p = false) from
            fun h => hc ⟨by omega, h.2.1, h.2.2⟩), ifn hc]
    step with received.spec fl i as ⟨b, hb⟩
    split
    · rename_i hbt
      have hrt : ¬ recv fl i.val = false := by rw [← hb, hbt]; decide
      simp only [Std.bind_ok]
      refine tail wk (WSame.refl _) (fun p => ?_)
      rw [ifn (fun h => hrt h.2)]
    · rename_i hbf
      have hrf : recv fl i.val = false := by rw [← hb]; simpa using hbf
      step as ⟨l, hl⟩
      step as ⟨l2, hl2⟩
      step with mul.wspec wk i l2 ht (by omega) as ⟨w1, hs1, hm, hfr⟩
      refine tail w1 hs1 (fun p => ?_)
      by_cases hp : p = i.val
      · rw [hp, ifp ⟨rfl, hrf⟩, hm, hl2, hl, sget_index er i (by omega)]
      · rw [ifn (fun h => hp h.1)]
        exact wv_of_wg (hfr p hp)
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    exact ⟨WSame.refl _, fun p => by rw [ifn (fun h => by have := h.1; omega)]⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-! ## The decoder -/

/-- A received value times the locator, through the computed logarithm. -/
theorem scaled_eq (exp log : Table) (ht : TableSpec exp log) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 65536) (p : Nat) (hp : p < 65536) (hpE : p ∉ E) (v : Nat)
    (hv : (v : Z) = ∑ j ∈ E.erase p, logZ log (p ^^^ j)) (a : Nat) (ha : a < 65536)
    (f : Polynomial GF) (hf : w a = Polynomial.eval (w p) f) :
    w (fmul a v) = Polynomial.eval (w p) (f * loc E) := by
  rw [fmul_locator exp log ht E hE p hp v hv a ha, w_val_self, mul_loc_eval,
    locProd_of_not_mem E p hpE, ← hf]
  rfl

/-- A transformed value divided by the derivative of the locator, through the computed
logarithm. -/
theorem revealed_eq (exp log : Table) (ht : TableSpec exp log) (E : Finset Nat)
    (hE : ∀ j ∈ E, j < 65536) (p : Nat) (hp : p < 65536) (v : Nat) (hv' : v ≤ 65535)
    (hv : (v : Z) = ∑ j ∈ E.erase p, logZ log (p ^^^ j)) (a : Nat) (ha : a < 65536)
    (y : GF) (hf : w a = y * ∏ j ∈ E.erase p, (w p + w j)) :
    w (fmul a (65535 - v)) = y := by
  rw [fmul_locator_inv exp log ht E hE p hp v hv' hv a ha, w_val_self]
  have e : pt a = y * locProd E p := hf
  rw [e, mul_assoc, mul_inv_cancel₀ (locProd_ne_zero E hE p hp), mul_one]

theorem mem_Er (fl : Flags) (O R c p : Nat) :
    p ∈ Er fl O R c ↔ p < c + O ∧ (recv fl p = false ∨ (R ≤ p ∧ p < c)) := by
  simp only [Er, mem_filter, mem_range]

theorem mem_Kn (fl : Flags) (O R c p : Nat) :
    p ∈ Kn fl O R c ↔ p < c + O ∧ (p < R ∨ c ≤ p) ∧ recv fl p = true := by
  simp only [Kn, mem_filter, mem_range]

/-- The transforms of the decoder leave at every erased position the value of the codeword
polynomial times the derivative of the locator. -/
theorem decode_domain.spec (wk : Work) (O R cs oe : Std.Usize) (er : Slice Std.U16) (fl : Flags)
    (mu k : Nat) (f : Polynomial GF) (ht : Tabs wk) (hk : k ≤ 16)
    (hch : Chunk O.val R.val (2 ^ mu) mu) (hcs : cs.val = 2 ^ mu)
    (hoe : oe.val = 2 ^ mu + O.val)
    (hlen : wk.elements.data.val.length = 2 ^ k) (hend : 2 ^ mu + O.val ≤ 2 ^ k)
    (herl : er.val.length = 2 ^ k)
    (her : ∀ i < 2 ^ k, zf er i =
      ∑ j ∈ (Er fl O.val R.val (2 ^ mu)).erase i, logZ wk.elements.log (i ^^^ j))
    (hdeg : f.degree < (2 ^ k - 2 ^ mu : Nat))
    (hcard : (Er fl O.val R.val (2 ^ mu)).card ≤ 2 ^ mu)
    (hval : ∀ p, p ∈ Kn fl O.val R.val (2 ^ mu) → wg wk p = Polynomial.eval (w p) f)
    (hzero : ∀ x, 2 ^ mu + O.val ≤ x → x < 2 ^ k → Polynomial.eval (w x) f = 0) :
    rate.schedule.decode_domain WInst FInst wk er fl R cs oe ⦃ r => WSame wk r ∧
      ∀ p ∈ Er fl O.val R.val (2 ^ mu), wg r p =
        Polynomial.eval (w p) f * ∏ j ∈ (Er fl O.val R.val (2 ^ mu)).erase p, (w p + w j) ⦄ := by
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hch
  have h2k : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  have hE : ∀ j ∈ Er fl O.val R.val (2 ^ mu), j < 2 ^ k := by
    intro j hj
    have := ((mem_Er _ _ _ _ _).mp hj).1
    omega
  have hE16 : ∀ j ∈ Er fl O.val R.val (2 ^ mu), j < 65536 := fun j hj => by
    have := hE j hj
    omega
  have key : ∀ p, p < 2 ^ mu + O.val → (p < R.val ∨ 2 ^ mu ≤ p) →
      w (if recv fl p = true then fmul (wv wk p) (sget er p) else 0) =
        Polynomial.eval (w p) (f * loc (Er fl O.val R.val (2 ^ mu))) := by
    intro p hp1 hp2
    by_cases hr : recv fl p = true
    · rw [ifp hr]
      apply scaled_eq wk.elements.exp wk.elements.log ht.1 _ hE16 p (by omega) _ _
        (her p (by omega)) _ (wv_lt _ _)
      · exact hval p ((mem_Kn _ _ _ _ _).mpr ⟨hp1, hp2, hr⟩)
      · intro hm
        rcases ((mem_Er _ _ _ _ _).mp hm).2 with h | h
        · rw [hr] at h
          exact absurd h (by decide)
        · omega
    · rw [ifn hr, Polynomial.eval_mul, loc_eval_of_mem _ p ((mem_Er _ _ _ _ _).mpr
        ⟨hp1, Or.inl (by simpa using hr)⟩), mul_zero]
      exact w_zero
  unfold rate.schedule.decode_domain
  step with shard_count.spec wk as ⟨n, hn⟩
  step with scale_received_loop.spec wk er fl R 0#usize ht (by omega) (by omega)
    as ⟨w1, hs1, hv1⟩
  step with zero.spec w1 R cs (by rw [hs1.len]; omega) as ⟨w2, hs2, hv2⟩
  step with scale_received_loop.spec w2 er fl oe cs ((hs1.trans hs2).tabs ht)
    (by rw [(hs1.trans hs2).len]; omega) (by omega) as ⟨w3, hs3, hv3⟩
  step with zero.spec w3 oe n (by rw [(hs1.trans (hs2.trans hs3)).len]; omega)
    as ⟨w4, hs4, hv4⟩
  have hs14 := hs1.trans (hs2.trans (hs3.trans hs4))
  have hpre : ∀ p < 2 ^ k, wg w4 p =
      Polynomial.eval (w p) (f * loc (Er fl O.val R.val (2 ^ mu))) := by
    intro p hp
    rw [hv4 p]
    by_cases h1 : oe.val ≤ p
    · rw [ifp ⟨h1, by omega⟩, Polynomial.eval_mul, hzero p (by omega) hp, zero_mul]
    · rw [ifn (fun h => h1 h.1), wg_eq, hv3 p]
      by_cases h2 : cs.val ≤ p
      · have e2 : wv w2 p = wv wk p := by
          have a := hv2 p
          rw [ifn (show ¬ (R.val ≤ p ∧ p < cs.val) by omega)] at a
          have b := hv1 p
          rw [ifn (show ¬ (0 ≤ p ∧ p < R.val) by omega)] at b
          rw [wv_of_wg a, b]
        rw [ifp (show cs.val ≤ p ∧ p < oe.val by omega), e2]
        exact key p (by omega) (by omega)
      · rw [ifn (show ¬ (cs.val ≤ p ∧ p < oe.val) by omega), ← wg_eq, hv2 p]
        by_cases h3 : R.val ≤ p
        · rw [ifp (show R.val ≤ p ∧ p < cs.val by omega), Polynomial.eval_mul,
            loc_eval_of_mem _ p ((mem_Er _ _ _ _ _).mpr ⟨by omega, Or.inr (by omega)⟩),
            mul_zero]
        · rw [ifn (show ¬ (R.val ≤ p ∧ p < cs.val) by omega), wg_eq, hv1 p,
            ifp (show 0 ≤ p ∧ p < R.val from ⟨Nat.zero_le _, by omega⟩)]
          exact key p (by omega) (by omega)
  step with ifft.wspec w4 0#usize n oe 0#usize k (hs14.tabs ht) hk (by omega) (by omega)
    (by rw [hs14.len]; scalar_tac) (by simp) (by scalar_tac) (fun t h1 h2 => by
      have a := hv4 t
      rw [ifp (show oe.val ≤ t ∧ t < n.val by omega)] at a
      simpa using a) as ⟨w5, hs5, hfr5, hv5⟩
  step with formal_derivative.wspec w5 (by rw [(hs14.trans hs5).len]; omega) as ⟨w6, hs6, hv6⟩
  step with fft.wspec w6 0#usize n oe 0#usize k ((hs14.trans (hs5.trans hs6)).tabs ht) hk
    (by omega) (by omega) (by rw [(hs14.trans (hs5.trans hs6)).len]; scalar_tac) (by simp)
    (by scalar_tac) as ⟨w7, hs7, hfr7, hv7⟩
  refine ⟨hs14.trans (hs5.trans (hs6.trans hs7)), ?_⟩
  intro p hp
  have hpe := ((mem_Er _ _ _ _ _).mp hp).1
  have h7 := hv7 p (by omega)
  simp only [Nat.zero_add] at h7
  rw [h7, hn, hlen]
  apply decode_math (2 ^ k) h2k f _ hE
    (lt_of_lt_of_le hdeg (Nat.cast_le.mpr (by omega))) (wg w5) (fun j => wg w6 j) _ _ p hp
  · intro t ht'
    have a := hv5 t (by omega)
    simp only [Nat.zero_add] at a
    rw [hn, hlen] at a
    rw [← hpre t ht']
    exact a
  · intro j hj
    have a := hv6 j (by rw [(hs14.trans hs5).len]; omega)
    rw [(hs14.trans hs5).len, hlen] at a
    exact a

/-- Production's high-rate decoder restores the values of the codeword polynomial at the
erased positions: `f` has degree below `2^k - 2^mu` and is zero from the end of the originals
on, the received shards hold its values, and at most a chunk of positions is erased. -/
theorem decode_high.spec (wk : Work) (O R : Std.Usize) (er : Slice Std.U16) (fl : Flags)
    (cr : Bool) (mu k : Nat) (f : Polynomial GF) (ht : Tabs wk) (hk : k ≤ 16)
    (hch : Chunk O.val R.val (2 ^ mu) mu)
    (hlen : wk.elements.data.val.length = 2 ^ k) (hend : 2 ^ mu + O.val ≤ 2 ^ k)
    (herl : er.val.length = 2 ^ k)
    (her : ∀ i < 2 ^ k, zf er i =
      ∑ j ∈ (Er fl O.val R.val (2 ^ mu)).erase i, logZ wk.elements.log (i ^^^ j))
    (hdeg : f.degree < (2 ^ k - 2 ^ mu : Nat))
    (hcard : (Er fl O.val R.val (2 ^ mu)).card ≤ 2 ^ mu)
    (hval : ∀ p, p ∈ Kn fl O.val R.val (2 ^ mu) → wg wk p = Polynomial.eval (w p) f)
    (hzero : ∀ x, 2 ^ mu + O.val ≤ x → x < 2 ^ k → Polynomial.eval (w x) f = 0) :
    rate.schedule.decode_high WInst FInst wk O R er fl cr ⦃ r => WSame wk r ∧
      ∀ p ∈ Er fl O.val R.val (2 ^ mu), (2 ^ mu ≤ p ∨ (cr = true ∧ p < R.val)) →
        wg r p = Polynomial.eval (w p) f ⦄ := by
  have hch' := hch
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hch'
  have h2k : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  have hE16 : ∀ j ∈ Er fl O.val R.val (2 ^ mu), j < 65536 := fun j hj => by
    have := ((mem_Er _ _ _ _ _).mp hj).1
    omega
  unfold rate.schedule.decode_high
  step with next_power_of_two.spec R mu hR1 hR2 hch.mu_le as ⟨cs, hcs⟩
  step as ⟨oe, hoe⟩
  step with decode_domain.spec wk O R cs oe er fl mu k f ht hk hch hcs (by omega) hlen hend
    herl her hdeg hcard hval hzero as ⟨w1, hs1, hv1⟩
  have rev : ∀ p ∈ Er fl O.val R.val (2 ^ mu),
      w (fmul (wv w1 p) (65535 - sget er p)) = Polynomial.eval (w p) f := by
    intro p hp
    have hpe := ((mem_Er _ _ _ _ _).mp hp).1
    exact revealed_eq wk.elements.exp wk.elements.log ht.1 _ hE16 p (by omega) _
      (by have := sget_lt er p; omega) (her p (by omega)) _ (wv_lt _ _) _ (hv1 p hp)
  step with reveal_missing_loop.spec w1 er fl oe cs (hs1.tabs ht) (by rw [hs1.len]; omega)
    (by omega) as ⟨w2, hs2, hv2⟩
  have orig : ∀ p ∈ Er fl O.val R.val (2 ^ mu), 2 ^ mu ≤ p →
      w (wv w2 p) = Polynomial.eval (w p) f := by
    intro p hp hge
    obtain ⟨hpe, hpr⟩ := (mem_Er _ _ _ _ _).mp hp
    have hrf : recv fl p = false := by
      rcases hpr with h | h
      · exact h
      · omega
    rw [hv2 p, ifp (show cs.val ≤ p ∧ p < oe.val ∧ recv fl p = false from
      ⟨by omega, by omega, hrf⟩)]
    exact rev p hp
  split
  · step with reveal_missing_loop.spec w2 er fl R 0#usize ((hs1.trans hs2).tabs ht)
      (by rw [(hs1.trans hs2).len]; omega) (by omega) as ⟨w3, hs3, hv3⟩
    refine ⟨hs1.trans (hs2.trans hs3), ?_⟩
    intro p hp hcond
    obtain ⟨hpe, hpr⟩ := (mem_Er _ _ _ _ _).mp hp
    rw [wg_eq, hv3 p]
    by_cases hpR : p < R.val
    · have hrf : recv fl p = false := by
        rcases hpr with h | h
        · exact h
        · omega
      rw [ifp (show 0 ≤ p ∧ p < R.val ∧ recv fl p = false from
        ⟨Nat.zero_le _, hpR, hrf⟩), hv2 p,
        ifn (show ¬ (cs.val ≤ p ∧ p < oe.val ∧ recv fl p = false) from
          fun h => by have := h.1; omega)]
      exact rev p hp
    · rw [ifn (show ¬ (0 ≤ p ∧ p < R.val ∧ recv fl p = false) from
        fun h => hpR h.2.1)]
      rcases hcond with h | h
      · exact orig p hp h
      · exact absurd h.2 hpR
  · rename_i hcr
    simp only [WP.spec_ok]
    refine ⟨hs1.trans hs2, ?_⟩
    intro p hp hcond
    rcases hcond with h | h
    · exact orig p hp h
    · exact absurd h.1 hcr

/-! ## The claim about the decoder -/

theorem place_received_high.spec (shards : alloc.vec.Vec Std.U16) (orig rcv : Slice Std.U16)
    (fl : Flags) (O R c : Std.Usize) (hR : R.val ≤ rcv.val.length) (hRc : R.val ≤ c.val)
    (hO : O.val ≤ orig.val.length) (hs : c.val + O.val ≤ shards.val.length) :
    formal.environment.harness.place_received_high shards orig rcv fl O R c ⦃ r =>
      r.val.length = shards.val.length ∧ ∀ p, gv r p =
        if p ∈ Kn fl O.val R.val c.val then (if p < R.val then gs rcv p else gs orig (p - c.val))
        else gv shards p ⦄ := by
  unfold formal.environment.harness.place_received_high
  step as ⟨e, he⟩
  step with place_received_high_loop.spec shards orig rcv fl R c e 0#usize hR hRc (by omega)
    (by omega) as ⟨r, hl, hv⟩
  refine ⟨hl, fun p => ?_⟩
  rw [hv p]
  simp only [mem_Kn]
  by_cases hr : recv fl p = true
  · simp only [hr, and_true, true_and, Nat.zero_le]
    split_ifs <;> first | rfl | omega
  · have hr' : recv fl p = false := by simpa using hr
    simp only [hr', Bool.false_eq_true, false_and, and_false, ↓reduceIte]

theorem decode_high_restores_erasures_true (input : formal.claims.inputs.DecodeHighRestoresErasures) :
    formal.claims.decode_high_restores_erasures input = RustM.ok true := by
  obtain ⟨work, O, R, c, n, flags, shards, cr, i⟩ := input
  apply ok_true
  unfold formal.claims.decode_high_restores_erasures
  simp only [clone.bind_vec_clone_u16, clone.bind_vec_clone_bool]
  step with high_chunk.spec O R c as ⟨b, hb⟩
  split
  · obtain ⟨mu, hch⟩ := hb (by assumption)
    have hch' := hch
    obtain ⟨hO, hR, hc, hR1, hR2, hO2⟩ := hch'
    step with high_size.spec O c n (by omega) as ⟨b1, hb1⟩
    split
    · obtain ⟨kk, hsz⟩ := hb1 (by assumption)
      obtain ⟨kappa, hmk, hnk⟩ := hsz.chunks hch
      have hsz' := hsz
      obtain ⟨hn2, hend, -⟩ := hsz'
      have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
      step with high_encoder_work_count.spec O c (by omega) (by omega) (by omega)
        as ⟨i2, P, hP, hP1, hP2⟩
      split
      · rename_i hlen
        simp only [Std.bind_ok]
        split
        · rename_i hsl
          have hlen' : work.val.length = P * 2 ^ mu := by
            have : work.val.length = i2.val := by rw [← hlen]; simp
            rw [this, hP, hc]
          have hsl' : shards.val.length = n.val := by
            have : alloc.vec.Vec.len shards = n := by simpa using hsl
            rw [← this]
            simp
          have hn65 : n.val ≤ 65536 := by
            have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
            rw [hnk, ← pow_add]
            exact this
          have hk16 : kk ≤ 16 := by
            have : 2 ^ kk ≤ 2 ^ 16 := by rw [← hn2]; exact hn65
            exact (Nat.pow_le_pow_iff_right (by decide)).mp this
          rw [hc] at hP1 hP2 hend hR1 hO2
          have hchunk : Chunk O.val R.val (2 ^ mu) mu := ⟨hO, hR, rfl, hR1, hR2, hO2⟩
          step with received_count_high.spec { data := flags } O R c (by omega)
            as ⟨count, hcount⟩
          split
          · simp
          · rename_i hcnt
            step with received.spec { data := flags } i as ⟨b2, hb2⟩
            split
            · simp
            · rename_i hnr
              have hrf : recv { data := flags } i.val = false := by
                rw [← hb2]
                simpa using hnr
              step as ⟨tables, htab⟩
              step as ⟨skew, hsk⟩
              step with copy_block_loop.spec work.deref 0#usize O (alloc.vec.Vec.new Std.U16)
                0#usize (by simp) (by rw [deref_val, hlen']; scalar_tac) (by simp)
                (by intro j hj; simp at hj) as ⟨originals, hol, hov⟩
              obtain ⟨f, hf⟩ := codeword_exists (wg (mkWork work tables skew)) (2 ^ mu) O.val
                (2 ^ kappa * 2 ^ mu) (by omega) (by omega)
              step with encode_high.spec (mkWork work tables skew) O R mu kappa P f ⟨htab, hsk⟩
                hmk hchunk hlen' hP1 hP2 (by omega) hf as ⟨ew, hsw, hvw⟩
              have hPM : 2 ^ mu ≤ P * 2 ^ mu := by
                rcases Nat.eq_zero_or_pos P with h | h
                · rw [h, Nat.zero_mul] at hP1
                  omega
                · exact Nat.le_mul_of_pos_left _ h
              have hewl : ew.elements.data.val.length = P * 2 ^ mu := by
                rw [hsw.len]
                exact hlen'
              step with place_received_high.spec shards originals.deref ew.elements.data.deref
                { data := flags } O R c (by rw [deref_val, hewl]; omega) (by omega)
                (by rw [deref_val, hol]) (by omega) as ⟨shards1, hs1l, hs1v⟩
              step with log_walsh.spec kk n tables.log hk16 hn2 as ⟨kernel, hkl, hkz⟩
              step as ⟨erasures, hev, hel⟩
              have hev' : erasures.slice.val = List.replicate n.val 0#u16 := hev
              simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
              step with locator_high.spec erasures.slice O R { data := flags } kernel.deref
                kk mu tables.log hk16 hchunk (by rw [← hn2, ← hel]; rfl) (by omega)
                (by
                  intro j
                  unfold sget
                  rw [hev']
                  by_cases hj : j < n.val
                  · simp [hj]
                  · simp [hj])
                (by rw [deref_eq]; exact hkl) (by rw [deref_eq]; exact hkz) as ⟨s5, hs5l, hs5z⟩
              have hcard : (Er { data := flags } O.val R.val (2 ^ mu)).card ≤ 2 ^ mu := by
                have h1 := card_Er { data := flags } O.val R.val (2 ^ mu)
                have h2 : count.val = (Kn { data := flags } O.val R.val (2 ^ mu)).card := by
                  rw [hcount, hc]
                have h3 : O.val ≤ count.val := by scalar_tac
                omega
              step with decode_high.spec (mkWork shards1 tables skew) O R
                (alloc.vec.Vec.deref { slice := s5 }) { data := flags }
                cr mu kk f ⟨htab, hsk⟩ hk16 hchunk (by show shards1.val.length = _; omega)
                (by omega) (by rw [deref_eq]; exact hs5l) (by rw [deref_eq]; exact hs5z)
                (by rw [← hn2, hnk]; exact hf.1) hcard
                (by
                  intro p hp
                  show gv shards1 p = _
                  have hp' := hp
                  rw [← hc] at hp'
                  rw [hs1v p, ifp hp']
                  obtain ⟨hp1, hp2, hp3⟩ := (mem_Kn _ _ _ _ _).mp hp
                  by_cases hpR : p < R.val
                  · rw [ifp hpR, gs_deref]
                    exact hvw p hpR
                  · rw [ifn hpR, gs_deref, hov _ (by omega), gs_deref, hc]
                    have h := hf.2.1 (p - 2 ^ mu) (by omega)
                    rw [show 2 ^ mu + (p - 2 ^ mu) = p by omega] at h
                    rw [h]
                    simp only [Nat.zero_add]
                    rfl)
                (fun x h1 h2 => hf.2.2 x h1 (by rw [← hnk, hn2]; exact h2)) as ⟨ew1, hsd, hvd⟩
              have hd1l : ew1.elements.data.val.length = n.val := by
                rw [hsd.len]
                show shards1.val.length = _
                omega
              split
              · have hiR : i.val < R.val := by scalar_tac
                split
                · rename_i hcr
                  step as ⟨i1, hi1⟩
                  step as ⟨i3, hi3⟩
                  simp only [decide_eq_true_eq]
                  apply UScalar.eq_of_val_eq
                  apply w_inj _ _ (by scalar_tac) (by scalar_tac)
                  rw [hi1, hi3, gv_index _ _ (by omega), gv_index _ _ (by omega)]
                  have h1 := hvd i.val ((mem_Er _ _ _ _ _).mpr ⟨by omega, Or.inl hrf⟩)
                    (Or.inr ⟨hcr, hiR⟩)
                  exact h1.trans (hvw i.val hiR).symm
                · simp
              · have hiR : ¬ i.val < R.val := by scalar_tac
                split
                · simp
                · have hic : c.val ≤ i.val := by scalar_tac
                  step as ⟨i1, hi1⟩
                  split
                  · simp
                  · have hie : i.val < c.val + O.val := by scalar_tac
                    step as ⟨i3, hi3⟩
                    step as ⟨i4, hi4⟩
                    step as ⟨i5, hi5⟩
                    simp only [decide_eq_true_eq]
                    apply UScalar.eq_of_val_eq
                    apply w_inj _ _ (by scalar_tac) (by scalar_tac)
                    rw [hi3, hi5, gv_index _ _ (by omega), gv_index _ _ (by omega), hi4,
                      hov _ (by omega), gs_deref]
                    have h1 := hvd i.val ((mem_Er _ _ _ _ _).mpr ⟨by omega, Or.inl hrf⟩)
                      (Or.inl (by omega))
                    have h := hf.2.1 (i.val - c.val) (by omega)
                    rw [show 2 ^ mu + (i.val - c.val) = i.val by omega] at h
                    simp only [Nat.zero_add]
                    exact h1.trans h
        · simp
      · simp
    · simp
  · simp

end
end
end commonware_verification_reed_solomon.high_decode
