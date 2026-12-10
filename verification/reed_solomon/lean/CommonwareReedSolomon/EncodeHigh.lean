module
public import CommonwareReedSolomon.HighCodeword
public import CommonwareReedSolomon.TransformClaims
public import CommonwareReedSolomon.Fwht

/-! # The high-rate encoder

Production's `encode_high` (`rate/schedule.rs`), run on shards of one field element each
(`formal/environment/model/rate.rs`), leaves the values of the codeword polynomial of the originals at the
recovery points: `encode_high.spec`. The claims `encode_high_evaluates_codeword_polynomial`
and `encode_high_is_linear` follow. The specifications of the work buffer's operations are
here too. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.high_encode
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
open commonware_verification_reed_solomon.novel_derivative
open commonware_verification_reed_solomon.high_codeword
open commonware_verification_reed_solomon.transform_claims
open formal.environment.model.elements.Elements.Insts formal.environment.model.rate.ElementWork.Insts
@[expose] public section
noncomputable section

/-! ## The work buffer of one element per shard -/

/-- The work buffer of the element model. -/
abbrev Work := formal.environment.model.rate.ElementWork

/-- The operations of the rate schedules on the element model. -/
abbrev WInst :=
  formal.environment.model.rate.ElementWork.Insts.Commonware_verification_reed_solomonRateScheduleWork

/-- Shard `i` of a work buffer, as a number. -/
def wv (wk : Work) (i : Nat) : Nat := (wk.elements.data.val[i]!).val

/-- Shard `i` of a work buffer, as a field element. -/
def wg (wk : Work) (i : Nat) : GF := g wk.elements i

theorem wg_eq (wk : Work) (i : Nat) : wg wk i = w (wv wk i) := rfl

theorem wv_lt (wk : Work) (i : Nat) : wv wk i < 65536 := by unfold wv; scalar_tac

/-- The tables and the number of shards are unchanged. -/
def WSame (a b : Work) : Prop := Same a.elements b.elements ∧ b.skew = a.skew

theorem WSame.refl (a : Work) : WSame a a := ⟨Same.refl _, rfl⟩

theorem WSame.trans {a b c : Work} (h1 : WSame a b) (h2 : WSame b c) : WSame a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem WSame.len {a b : Work} (h : WSame a b) :
    b.elements.data.val.length = a.elements.data.val.length := h.1.1

/-- The tables are production's. -/
def Tabs (wk : Work) : Prop :=
  TableSpec wk.elements.exp wk.elements.log ∧ SkewSpec wk.elements.log wk.skew

theorem WSame.tabs {a b : Work} (h : WSame a b) (ht : Tabs a) : Tabs b := by
  refine ⟨h.1.tables ht.1, ?_⟩
  rw [h.1.2.2, h.2]
  exact ht.2

theorem shard_count.spec (wk : Work) :
    WInst.shard_count wk ⦃ r => r.val = wk.elements.data.val.length ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.shard_count
    wk ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.shard_count
  simp

theorem zero_range_loop.spec (data : Slice Std.U16) (stop i : Std.Usize)
    (hstop : stop.val ≤ data.val.length) :
    formal.environment.model.rate.zero_range_loop data stop i ⦃ r => r.val.length = data.val.length ∧
      ∀ k, gs r k = if i.val ≤ k ∧ k < stop.val then 0 else gs data k ⦄ := by
  unfold formal.environment.model.rate.zero_range_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨s, hs⟩
    step as ⟨i1, hi1⟩
    step with zero_range_loop.spec s stop i1 (by rw [hs]; simp; exact hstop) as ⟨r, hl, hv⟩
    refine ⟨by rw [hl, hs]; simp, ?_⟩
    intro k
    rw [hv k, hs]
    by_cases hk : k = i.val
    · subst hk
      rw [fwht.ifn (by omega), fwht.ifp (by omega), gs_set_eq _ _ _ (by omega)]
      exact w_zero
    · rw [gs_set_ne _ _ _ _ hk]
      by_cases hc : i.val ≤ k ∧ k < stop.val
      · rw [fwht.ifp (by omega), fwht.ifp hc]
      · rw [fwht.ifn (by omega), fwht.ifn hc]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
    intro k
    rw [fwht.ifn (by omega)]
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

theorem zero.spec (wk : Work) (start stop : Std.Usize)
    (hstop : stop.val ≤ wk.elements.data.val.length) :
    WInst.zero wk start stop ⦃ r => WSame wk r ∧
      ∀ k, wg r k = if start.val ≤ k ∧ k < stop.val then 0 else wg wk k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.zero
    wk start stop ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.zero
  simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok, formal.environment.model.rate.zero_range]
  step with zero_range_loop.spec wk.elements.data.slice stop start hstop as ⟨r, hl, hv⟩
  exact ⟨⟨⟨hl, rfl, rfl⟩, rfl⟩, hv⟩

theorem clear.spec (wk : Work) (i : Std.Usize) (hi : i.val < wk.elements.data.val.length) :
    WInst.clear wk i ⦃ r => WSame wk r ∧ wg r i.val = 0 ∧
      ∀ k, k ≠ i.val → wg r k = wg wk k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.clear
    wk i ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.clear
  step as ⟨i1, back, hi1, hback⟩
  subst hback
  refine ⟨⟨⟨by simp, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · show gv _ _ = 0
    rw [gv_set_eq _ _ _ hi]
    exact w_zero
  · intro k hk
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ hk]

theorem mul.wspec (wk : Work) (i : Std.Usize) (l : Std.U16) (ht : Tabs wk)
    (hi : i.val < wk.elements.data.val.length) :
    WInst.mul wk i l ⦃ r => WSame wk r ∧ wv r i.val = fmul (wv wk i.val) l.val ∧
      ∀ k, k ≠ i.val → wg r k = wg wk k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.mul
    wk i l ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.mul
  step as ⟨value, hvalue⟩
  step with mul.spec value l wk.elements.exp wk.elements.log ht.1 as ⟨p, hp⟩
  step as ⟨i1, back, hi1, hback⟩
  subst hback
  refine ⟨⟨⟨by simp, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · have e : (wk.elements.data.set i p).val[i.val]! = p := by simp [hi]
    show ((wk.elements.data.set i p).val[i.val]!).val = fmul (wk.elements.data.val[i.val]!).val _
    rw [e, hp, hvalue]
    simp [hi]
  · intro k hk
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ hk]

theorem xor_within.wspec (wk : Work) (x y count : Std.Usize)
    (hxy : x.val + count.val ≤ y.val) (hy : y.val + count.val ≤ wk.elements.data.val.length) :
    WInst.xor_within wk x y count ⦃ r => WSame wk r ∧
      (∀ j < count.val, wg r (x.val + j) = wg wk (x.val + j) + wg wk (y.val + j)) ∧
      ∀ k, (k < x.val ∨ x.val + count.val ≤ k) → wg r k = wg wk k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.xor_within
    wk x y count ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.xor_within
  step with derivative.xor_within.spec wk.elements x y count hxy hy as ⟨e, hf, hv⟩
  refine ⟨⟨⟨hf.2.2, hf.1, hf.2.1⟩, rfl⟩, ?_, ?_⟩
  · intro j hj
    have h := hv (x.val + j)
    rw [fwht.ifp (by omega), show x.val + j - x.val + y.val = y.val + j by omega] at h
    exact h
  · intro k hk
    have h := hv k
    rw [fwht.ifn (by omega)] at h
    exact h

theorem fft.wspec (wk : Work) (pos size trunc delta : Std.Usize) (k : Nat) (ht : Tabs wk)
    (hk : k ≤ 16) (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ wk.elements.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536) :
    WInst.fft wk pos size trunc delta ⦃ r => WSame wk r ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → wg r i = wg wk i) ∧
      ∀ t < trunc.val, wg r (pos.val + t) =
        novEval (fun j => wg wk (pos.val + j)) size.val (delta.val + t) ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.fft
    wk pos size trunc delta ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.fft
  step with fft.spec wk.elements wk.skew pos size trunc delta k ht.1 ht.2 hk hsize htr hlen hdel
    hbound as ⟨e, hs, hf, hv⟩
  exact ⟨⟨hs, rfl⟩, hf, hv⟩

theorem ifft.wspec (wk : Work) (pos size trunc delta : Std.Usize) (k : Nat) (ht : Tabs wk)
    (hk : k ≤ 16) (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ wk.elements.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536)
    (hz : ∀ t, trunc.val ≤ t → t < size.val → wg wk (pos.val + t) = 0) :
    WInst.ifft wk pos size trunc delta ⦃ r => WSame wk r ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → wg r i = wg wk i) ∧
      ∀ t < size.val, novEval (fun j => wg r (pos.val + j)) size.val (delta.val + t) =
        wg wk (pos.val + t) ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.ifft
    wk pos size trunc delta ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.ifft
  step with ifft.spec wk.elements wk.skew pos size trunc delta k ht.1 ht.2 hk hsize htr hlen hdel
    hbound hz as ⟨e, hs, hf, hv⟩
  exact ⟨⟨hs, rfl⟩, hf, hv⟩

theorem formal_derivative.wspec (wk : Work) (hn : wk.elements.data.val.length ≤ 65536) :
    WInst.formal_derivative wk ⦃ r => WSame wk r ∧
      ∀ k < wk.elements.data.val.length,
        wg r k = wg wk k + derivCoeff (wg wk) wk.elements.data.val.length k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.formal_derivative
    wk ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.formal_derivative
  step with derivative.formal_derivative.spec wk.elements hn as ⟨e, h1, h2, h3, h4⟩
  exact ⟨⟨⟨h3, h1, h2⟩, rfl⟩, h4⟩

/-! ## Rounding up to a power of two -/

theorem next_power_of_two_loop.spec (n power : Std.Usize) (j : Nat) (hn : n.val ≤ 65536)
    (hp : power.val = 2 ^ j) (hinv : j = 0 ∨ 2 ^ (j - 1) < n.val) :
    rate.schedule.next_power_of_two_loop n power ⦃ r => ∃ k, r.val = 2 ^ k ∧ n.val ≤ r.val ∧
      (k = 0 ∨ 2 ^ (k - 1) < n.val) ⦄ := by
  unfold rate.schedule.next_power_of_two_loop
  have hnb := numBits_ge
  split
  · have hlt : power.val < n.val := by scalar_tac
    step as ⟨p1, hp1, _⟩
    have h2 : p1.val = 2 * power.val := shift_val power p1 (by omega) hp1
    have hpos : 0 < power.val := by rw [hp]; exact Nat.two_pow_pos j
    exact next_power_of_two_loop.spec n p1 (j + 1) hn (by rw [h2, hp, pow_succ]; ring)
      (Or.inr (by rw [Nat.add_sub_cancel, ← hp]; exact hlt))
  · have hge : n.val ≤ power.val := by scalar_tac
    step*
termination_by n.val - power.val
decreasing_by
  scalar_decr_tac

/-- At most one power of two is `n` rounded up. -/
theorem pow_two_unique (a b n : Nat) (ha : n ≤ 2 ^ a) (ha' : a = 0 ∨ 2 ^ (a - 1) < n)
    (hb : n ≤ 2 ^ b) (hb' : b = 0 ∨ 2 ^ (b - 1) < n) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rcases hb' with hb' | hb'
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ b - 1 by omega)
      omega
  · exact h
  · rcases ha' with ha' | ha'
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ a - 1 by omega)
      omega

/-- Production's `next_power_of_two` returns the power of two that is `n` rounded up. -/
theorem next_power_of_two.spec (n : Std.Usize) (mu : Nat) (hn : n.val ≤ 2 ^ mu)
    (hmu : mu = 0 ∨ 2 ^ (mu - 1) < n.val) (h16 : mu ≤ 16) :
    rate.schedule.next_power_of_two n ⦃ r => r.val = 2 ^ mu ⦄ := by
  have h65 : 2 ^ mu ≤ 65536 := Nat.pow_le_pow_right (by decide) h16
  step with next_power_of_two_loop.spec n 1#usize 0 (by omega) rfl (Or.inl rfl)
    as ⟨r, k, hk, h1, h2⟩
  rw [hk, pow_two_unique k mu n.val (by omega) h2 hn hmu]

/-! ## The layout -/

/-- Supported counts and their chunk size. -/
def Chunk (O R c mu : Nat) : Prop :=
  0 < O ∧ 0 < R ∧ c = 2 ^ mu ∧ R ≤ c ∧ (mu = 0 ∨ 2 ^ (mu - 1) < R) ∧ c + O ≤ 65536

theorem Chunk.mu_le {O R c mu : Nat} (h : Chunk O R c mu) : mu ≤ 16 := by
  obtain ⟨_, _, h3, _, _, h6⟩ := h
  have : 2 ^ mu < 2 ^ 17 := by omega
  have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp this
  omega

/-- The exponent of the power of two that is `n` rounded up. -/
theorem clog_round (n : Nat) (hn : n ≤ 65536) :
    n ≤ 2 ^ Nat.clog 2 n ∧ (Nat.clog 2 n = 0 ∨ 2 ^ (Nat.clog 2 n - 1) < n) ∧
      Nat.clog 2 n ≤ 16 := by
  refine ⟨Nat.le_pow_clog (by decide) n, ?_, (Nat.clog_le_iff_le_pow (by decide)).2 hn⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · right
    exact Nat.pow_pred_clog_lt_self (by decide) h
  · left
    exact Nat.clog_of_right_le_one h 2

/-- Production's `high_supports` accepts counts with a chunk size. -/
theorem high_supports.spec (O R : Std.Usize) :
    rate.schedule.high_supports O R ⦃ b => b = true →
      ∃ mu, ∃ c : Std.Usize, Chunk O.val R.val c.val mu ⦄ := by
  unfold rate.schedule.high_supports
  simp only [engine.field.GF_ORDER]
  split
  · split
    · split
      · split
        · have hR : R.val < 65536 := by scalar_tac
          obtain ⟨h1, h2, h3⟩ := clog_round R.val (by omega)
          step with next_power_of_two.spec R (Nat.clog 2 R.val) h1 h2 h3 as ⟨c, hc⟩
          have h65 : c.val ≤ 65536 := by
            rw [hc]
            exact Nat.pow_le_pow_right (by decide) h3
          have hsz := usize_size_ge
          step as ⟨i1, hi1⟩
          intro hle
          have hle' : i1.val ≤ 65536 := by simpa using hle
          exact ⟨Nat.clog 2 R.val, c, by scalar_tac, by scalar_tac, hc, by omega, h2,
            by scalar_tac⟩
        · simp
      · simp
    · simp
  · simp

/-- The chunk size of supported counts. -/
theorem chunk_size.spec (O R c : Std.Usize) (mu : Nat) (h : Chunk O.val R.val c.val mu) :
    rate.schedule.next_power_of_two R ⦃ r => r = c ⦄ := by
  have h16 := Chunk.mu_le h
  obtain ⟨_, _, h3, h4, h5, _⟩ := h
  step with next_power_of_two.spec R mu (by omega) h5 h16 as ⟨r, hr⟩
  exact UScalar.eq_of_val_eq (by rw [hr, h3])

/-- The number of decoding points. -/
def Size (O c n kk : Nat) : Prop := n = 2 ^ kk ∧ c + O ≤ n ∧ n / 2 < c + O

/-- Production's `high_decoder_work_count` is the number of decoding points. -/
theorem high_decoder_work_count.spec (O R c : Std.Usize) (mu : Nat)
    (h : Chunk O.val R.val c.val mu) :
    rate.schedule.high_decoder_work_count O R ⦃ n => ∃ kk, Size O.val c.val n.val kk ⦄ := by
  unfold rate.schedule.high_decoder_work_count
  step with chunk_size.spec O R c mu h as ⟨r, hr⟩
  subst hr
  have h6 := h.2.2.2.2.2
  step as ⟨e, he⟩
  obtain ⟨h1, h2, h3⟩ := clog_round e.val (by omega)
  step with next_power_of_two.spec e (Nat.clog 2 e.val) h1 h2 h3 as ⟨n, hn⟩
  have hO := h.1
  have hlt : n.val / 2 < e.val := by
    rw [hn]
    rcases Nat.eq_zero_or_pos (Nat.clog 2 e.val) with h0 | h0
    · rw [h0, pow_zero]
      omega
    · have hp : 2 ^ Nat.clog 2 e.val = 2 * 2 ^ (Nat.clog 2 e.val - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hp, Nat.mul_div_cancel_left _ (by decide)]
      rcases h2 with h2 | h2
      · omega
      · exact h2
  exact ⟨Nat.clog 2 e.val, hn, by rw [hn]; omega, by omega⟩

/-- The decoding points are `2^kappa` chunks. -/
theorem Size.chunks {O R c mu n kk : Nat} (hc : Chunk O R c mu) (hs : Size O c n kk) :
    ∃ kappa, mu + kappa ≤ 16 ∧ n = 2 ^ kappa * 2 ^ mu := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  obtain ⟨s1, s2, s3⟩ := hs
  have hmk : mu ≤ kk := by
    have : 2 ^ mu ≤ 2 ^ kk := by omega
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp this
  have hk16 : kk ≤ 16 := by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, kk = m + 1 := ⟨kk - 1, by omega⟩
      rw [s1, pow_succ, Nat.mul_div_cancel _ (by decide)] at s3
      have : 2 ^ m < 2 ^ 16 := by omega
      have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp this
      omega
  refine ⟨kk - mu, by omega, ?_⟩
  rw [s1, ← pow_add]
  congr 1
  omega

theorem next_multiple_of.spec (O c : Std.Usize) (hc : 0 < c.val) (hO : O.val < 65536)
    (hc' : c.val ≤ 65536) :
    rate.schedule.next_multiple_of O c ⦃ r => ∃ P, r.val = P * c.val ∧
      O.val ≤ P * c.val ∧ P * c.val < O.val + c.val ⦄ := by
  unfold rate.schedule.next_multiple_of
  step as ⟨l, hl⟩
  have hdm := Nat.div_add_mod O.val c.val
  have hml := Nat.mod_lt O.val hc
  rw [Nat.mul_comm] at hdm
  split
  · have h0 : O.val % c.val = 0 := by
      have : l.val = 0 := by scalar_tac
      omega
    simp only [WP.spec_ok]
    exact ⟨O.val / c.val, by omega, by omega, by omega⟩
  · have h0 : O.val % c.val ≠ 0 := by
      have : l.val ≠ 0 := by scalar_tac
      omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    exact ⟨O.val / c.val + 1, by rw [Nat.add_mul]; omega, by rw [Nat.add_mul]; omega,
      by rw [Nat.add_mul]; omega⟩

/-- Production's `high_encoder_work_count` is a number of whole chunks. -/
theorem high_encoder_work_count.spec (O R c : Std.Usize) (mu : Nat)
    (h : Chunk O.val R.val c.val mu) :
    rate.schedule.high_encoder_work_count O R ⦃ r => ∃ P, r.val = P * c.val ∧
      O.val ≤ P * c.val ∧ P * c.val < O.val + c.val ⦄ := by
  unfold rate.schedule.high_encoder_work_count
  step with chunk_size.spec O R c mu h as ⟨r, hr⟩
  subst hr
  obtain ⟨_, _, h3, _, _, h6⟩ := h
  have : 0 < 2 ^ mu := Nat.two_pow_pos mu
  exact next_multiple_of.spec O r (by omega) (by omega) (by omega)

/-! ## The encoder -/

/-- The value of the codeword polynomial at point `t` of chunk `q`. -/
theorem chunk_value (f : Polynomial GF) (v : Nat → GF) (M O N q t : Nat)
    (hf : IsCodeword f v M O N) (hq : 1 ≤ q) (hx : q * M + t < N) :
    Polynomial.eval (w (q * M + t)) f =
      if (q - 1) * M + t < O then v ((q - 1) * M + t) else 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e : (p + 1) * M + t = M + (p * M + t) := by rw [Nat.add_mul]; omega
  rw [Nat.add_sub_cancel, e]
  by_cases h : p * M + t < O
  · rw [fwht.ifp h, hf.2.1 _ h]
  · rw [fwht.ifn h, hf.2.2 _ (by omega) (by omega)]

/-- An inverse transform of one chunk leaves the coefficients that interpolate its values. -/
theorem ifft_chunk (e : Work) (pos cs trunc delta : Std.Usize) (mu q : Nat) (Dq : Nat → GF)
    (ht : Tabs e) (hmu : mu ≤ 16) (hcs : cs.val = 2 ^ mu) (htr : trunc.val ≤ cs.val)
    (hlen : pos.val + cs.val ≤ e.elements.data.val.length) (hdelta : delta.val = q * 2 ^ mu)
    (hbound : delta.val + cs.val ≤ 65536)
    (hz : ∀ t, trunc.val ≤ t → t < cs.val → wg e (pos.val + t) = 0)
    (hDq : ∀ t < 2 ^ mu, novEval Dq (2 ^ mu) (q * 2 ^ mu + t) = wg e (pos.val + t)) :
    WInst.ifft e pos cs trunc delta ⦃ r => WSame e r ∧
      (∀ i, (i < pos.val ∨ pos.val + cs.val ≤ i) → wg r i = wg e i) ∧
      ∀ j < 2 ^ mu, wg r (pos.val + j) = Dq j ⦄ := by
  step with ifft.wspec e pos cs trunc delta mu ht hmu hcs htr hlen
    (by rw [hcs, hdelta]; exact Dvd.intro_left _ rfl) hbound hz as ⟨r, hs, hfr, hv⟩
  refine ⟨hs, hfr, ?_⟩
  apply novEval_block_inj (fun j => wg r (pos.val + j)) Dq (2 ^ mu) (q * 2 ^ mu)
    (by rw [← hdelta, ← hcs]; exact hbound)
  intro t ht'
  have h := hv t (by rw [hcs]; exact ht')
  rw [hcs, hdelta] at h
  rw [h, hDq t ht']

/-- The state after the first `p` chunks of originals: the first chunk holds the sum of their
coefficients and the later chunks are untouched. -/
def Inv (wk : Work) (D : Nat → Nat → GF) (mu p : Nat) (e : Work) : Prop :=
  WSame wk e ∧ (∀ s < 2 ^ mu, wg e s = ∑ q ∈ Finset.range p, D (q + 1) s) ∧
    ∀ k, p * 2 ^ mu ≤ k → wg e k = wg wk k

theorem full_chunks_loop.spec (wk e : Work) (O cs start : Std.Usize) (mu kappa P p : Nat)
    (f : Polynomial GF) (D : Nat → Nat → GF) (ht : Tabs wk) (hmk : mu + kappa ≤ 16)
    (hcs : cs.val = 2 ^ mu) (hlen : wk.elements.data.val.length = P * 2 ^ mu)
    (hP1 : O.val ≤ P * 2 ^ mu) (hPQ : P < 2 ^ kappa)
    (hf : IsCodeword f (wg wk) (2 ^ mu) O.val (2 ^ kappa * 2 ^ mu))
    (hD : ∀ q, 1 ≤ q → q ≤ P → ∀ t < 2 ^ mu,
      novEval (D q) (2 ^ mu) (q * 2 ^ mu + t) = Polynomial.eval (w (q * 2 ^ mu + t)) f)
    (hstart : start.val = p * 2 ^ mu) (hp : 1 ≤ p) (hpO : p * 2 ^ mu ≤ O.val)
    (hinv : Inv wk D mu p e) :
    rate.schedule.encode_high_full_chunks_loop WInst e O cs start ⦃ res =>
      ∃ p', res.1.val = p' * 2 ^ mu ∧ p' * 2 ^ mu ≤ O.val ∧ O.val < p' * 2 ^ mu + 2 ^ mu ∧
        Inv wk D mu p' res.2 ⦄ := by
  unfold rate.schedule.encode_high_full_chunks_loop
  have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
  have hN : 2 ^ kappa * 2 ^ mu ≤ 65536 := by
    have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← pow_add]
    exact this
  have hPN : (P + 1) * 2 ^ mu ≤ 2 ^ kappa * 2 ^ mu := Nat.mul_le_mul_right _ (by omega)
  have eP : (P + 1) * 2 ^ mu = P * 2 ^ mu + 2 ^ mu := by rw [Nat.add_mul, Nat.one_mul]
  have e1 : (p + 1) * 2 ^ mu = p * 2 ^ mu + 2 ^ mu := by rw [Nat.add_mul, Nat.one_mul]
  step as ⟨i, hi⟩
  split
  · have hle : i.val ≤ O.val := by scalar_tac
    have hpP : p + 1 ≤ P := by
      have : (p + 1) * 2 ^ mu ≤ P * 2 ^ mu := by omega
      exact Nat.le_of_mul_le_mul_right this hM
    have hp2 := Nat.mul_le_mul_right (2 ^ mu) hpP
    have hslen : start.val + cs.val ≤ e.elements.data.val.length := by
      rw [hinv.1.len, hlen]
      omega
    step with ifft_chunk e start cs cs i mu (p + 1) (D (p + 1)) (hinv.1.tabs ht) (by omega) hcs
      (le_refl _) hslen (by omega) (by omega) (fun t h1 h2 => by omega) (fun t ht' => by
        rw [hD (p + 1) (by omega) hpP t ht', chunk_value f _ _ _ _ (p + 1) t hf (by omega)
          (by omega), Nat.add_sub_cancel, fwht.ifp (by omega), hstart, hinv.2.2 _ (by omega)])
      as ⟨e1', hs1, hfr1, hv1⟩
    have hpM := Nat.mul_le_mul_right (2 ^ mu) hp
    rw [Nat.one_mul] at hpM
    step with xor_within.wspec e1' 0#usize start cs (by scalar_tac)
      (by rw [hs1.len]; exact hslen) as ⟨e2, hs2, hx2, hfr2⟩
    have hinv2 : Inv wk D mu (p + 1) e2 := by
      refine ⟨hinv.1.trans (hs1.trans hs2), ?_, ?_⟩
      · intro s hs
        have h := hx2 s (by omega)
        simp only [Nat.zero_add] at h
        rw [h, hfr1 s (by omega), hinv.2.1 s hs, hv1 s hs, Finset.sum_range_succ]
      · intro k hk
        rw [hfr2 k (by scalar_tac), hfr1 k (by omega), hinv.2.2 k (by omega)]
    exact full_chunks_loop.spec wk e2 O cs i mu kappa P (p + 1) f D ht hmk hcs hlen hP1 hPQ hf
      hD (by omega) (by omega) (by omega) hinv2
  · have hgt : O.val < i.val := by scalar_tac
    step*
termination_by O.val - start.val
decreasing_by scalar_decr_tac

/-- The last step of the encoder: the transform of the first chunk. -/
theorem fft_finish (wk e : Work) (cs R : Std.Usize) (mu kappa P : Nat) (f : Polynomial GF)
    (D : Nat → Nat → GF) (ht : Tabs wk) (hmk : mu + kappa ≤ 16) (hcs : cs.val = 2 ^ mu)
    (hR : R.val ≤ 2 ^ mu) (hlen : wk.elements.data.val.length = P * 2 ^ mu) (hP : 1 ≤ P)
    (hfin : ∀ t < 2 ^ mu, novEval (fun s => ∑ q ∈ Finset.range P, D (q + 1) s) (2 ^ mu) t =
      Polynomial.eval (w t) f)
    (hinv : Inv wk D mu P e) :
    WInst.fft e 0#usize cs R 0#usize ⦃ r => WSame wk r ∧
      ∀ i < R.val, wg r i = Polynomial.eval (w i) f ⦄ := by
  have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
  have h65 : 2 ^ mu ≤ 65536 := Nat.pow_le_pow_right (by decide) (show mu ≤ 16 by omega)
  have hPM := Nat.mul_le_mul_right (2 ^ mu) hP
  step with fft.wspec e 0#usize cs R 0#usize mu (hinv.1.tabs ht) (by omega) hcs (by omega)
    (by rw [hinv.1.len, hlen]; scalar_tac) (by simp) (by scalar_tac) as ⟨r, hs, hfr, hv⟩
  refine ⟨hinv.1.trans hs, ?_⟩
  intro i hi
  have h := hv i hi
  simp only [Nat.zero_add] at h
  rw [h, hcs, ← hfin i (by omega)]
  exact novEval_congr _ _ _ _ (fun j hj => hinv.2.1 j hj)

/-- Production's high-rate encoder leaves the values of the codeword polynomial of the
originals at the recovery points. The work buffer holds `P` chunks of `2^mu` shards, the
originals rounded up, and `2^kappa` chunks of points cover the recovery chunk and the
originals. -/
theorem encode_high.spec (wk : Work) (O R : Std.Usize) (mu kappa P : Nat) (f : Polynomial GF)
    (ht : Tabs wk) (hmk : mu + kappa ≤ 16) (hc : Chunk O.val R.val (2 ^ mu) mu)
    (hlen : wk.elements.data.val.length = P * 2 ^ mu) (hP1 : O.val ≤ P * 2 ^ mu)
    (hP2 : P * 2 ^ mu < O.val + 2 ^ mu) (hN : 2 ^ mu + O.val ≤ 2 ^ kappa * 2 ^ mu)
    (hf : IsCodeword f (wg wk) (2 ^ mu) O.val (2 ^ kappa * 2 ^ mu)) :
    rate.schedule.encode_high WInst wk O R ⦃ r => WSame wk r ∧
      ∀ i < R.val, wg r i = Polynomial.eval (w i) f ⦄ := by
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hc
  have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
  have hNle : 2 ^ kappa * 2 ^ mu ≤ 65536 := by
    have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← pow_add]
    exact this
  have hP : 1 ≤ P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, Nat.zero_mul] at hP1
      omega
    · exact h0
  have hPQ : P < 2 ^ kappa := Nat.lt_of_mul_lt_mul_right (a := 2 ^ mu) (by omega)
  have hPN : (P + 1) * 2 ^ mu ≤ 2 ^ kappa * 2 ^ mu := Nat.mul_le_mul_right _ (by omega)
  have eP : (P + 1) * 2 ^ mu = P * 2 ^ mu + 2 ^ mu := by rw [Nat.add_mul, Nat.one_mul]
  have hPM := Nat.mul_le_mul_right (2 ^ mu) hP
  rw [Nat.one_mul] at hPM
  obtain ⟨D, hD, hfin⟩ := encode_math mu kappa P hmk hPQ f hf.1
    (fun x h1 h2 => hf.2.2 x (by omega) h2)
  unfold rate.schedule.encode_high
  step with next_power_of_two.spec R mu hR1 hR2 (by omega) as ⟨cs, hcs⟩
  obtain ⟨fc, hfce, hfcv⟩ : ∃ fc : Std.Usize,
      (if O < cs then RustM.ok O else RustM.ok cs : RustM Std.Usize) = RustM.ok fc ∧
        fc.val = min O.val (2 ^ mu) := by
    by_cases h : O < cs
    · exact ⟨O, by simp only [h, ↓reduceIte], by scalar_tac⟩
    · exact ⟨cs, by simp only [h, ↓reduceIte], by scalar_tac⟩
  rw [hfce]
  simp only [Std.bind_ok]
  step with zero.spec wk fc cs (by rw [hlen, hcs]; exact hPM) as ⟨w1, hs1, hv1⟩
  have h0 : (0#usize).val = 0 := rfl
  step with ifft_chunk w1 0#usize cs fc cs mu 1 (D 1) (hs1.tabs ht) (by omega) hcs (by omega)
    (by rw [hs1.len, hlen, h0, hcs]; omega) (by rw [hcs, Nat.one_mul]) (by omega)
    (fun t h1 h2 => by rw [h0, Nat.zero_add, hv1 t, fwht.ifp (by omega)]) (fun t ht' => by
      rw [hD 1 (le_refl _) hP t ht', chunk_value f _ _ _ _ 1 t hf (le_refl _) (by omega),
        Nat.sub_self, Nat.zero_mul, Nat.zero_add, h0, Nat.zero_add, hv1 t]
      by_cases hto : t < O.val
      · rw [fwht.ifp hto, fwht.ifn (by omega)]
      · rw [fwht.ifn hto, fwht.ifp (by omega)]) as ⟨w2, hs2, hfr2, hv2⟩
  have hinv1 : Inv wk D mu 1 w2 := by
    refine ⟨hs1.trans hs2, ?_, ?_⟩
    · intro s hs
      have h := hv2 s hs
      rw [Nat.zero_add] at h
      rw [h, Finset.sum_range_one]
    · intro k hk
      rw [hfr2 k (by omega), hv1 k, fwht.ifn (by omega)]
  split
  · have hgt : 2 ^ mu < O.val := by scalar_tac
    step with full_chunks_loop.spec wk w2 O cs cs mu kappa P 1 f D ht hmk hcs hlen hP1 hPQ hf hD
      (by rw [hcs, Nat.one_mul]) (le_refl _) (by omega) hinv1
      as ⟨res, p', hst, hp1, hp2, hinv4⟩
    obtain ⟨start, w4⟩ := res
    dsimp only at hst hinv4 ⊢
    step as ⟨last, hlast⟩
    have hlastv : last.val = O.val - p' * 2 ^ mu := by
      rw [hlast, hcs]
      have e : O.val = (O.val - p' * 2 ^ mu) + p' * 2 ^ mu := by omega
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have e1 : (p' + 1) * 2 ^ mu = p' * 2 ^ mu + 2 ^ mu := by rw [Nat.add_mul, Nat.one_mul]
    have hp'1 : 2 ^ mu ≤ p' * 2 ^ mu := by
      rcases Nat.eq_zero_or_pos p' with h | h
      · rw [h, Nat.zero_mul] at hp2
        omega
      · exact Nat.le_mul_of_pos_left _ h
    split
    · have hpos : 0 < last.val := by scalar_tac
      have hPp : P = p' + 1 := by
        have a : p' < P := Nat.lt_of_mul_lt_mul_right (a := 2 ^ mu) (by omega)
        have b : P < p' + 2 := by
          have e2 : (p' + 2) * 2 ^ mu = p' * 2 ^ mu + 2 * 2 ^ mu := by rw [Nat.add_mul]
          exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ mu) (by omega)
        omega
      subst hPp
      step as ⟨i, hi⟩
      step with shard_count.spec w4 as ⟨i1, hi1⟩
      step with zero.spec w4 i i1 (by omega) as ⟨w5, hs5, hv5⟩
      step as ⟨i2, hi2⟩
      step with ifft_chunk w5 start cs last i2 mu (p' + 1) (D (p' + 1))
        ((hinv4.1.trans hs5).tabs ht) (by omega) hcs (by omega)
        (by rw [(hinv4.1.trans hs5).len, hlen]; omega) (by omega) (by omega)
        (fun t h1 h2 => by rw [hv5, fwht.ifp (by rw [hi1, hinv4.1.len, hlen]; omega)])
        (fun t ht' => by
          rw [hD (p' + 1) (by omega) (le_refl _) t ht', chunk_value f _ _ _ _ (p' + 1) t hf
            (by omega) (by omega), Nat.add_sub_cancel, hv5]
          by_cases hto : p' * 2 ^ mu + t < O.val
          · rw [fwht.ifp hto, fwht.ifn (by omega), hst, hinv4.2.2 _ (by omega)]
          · rw [fwht.ifn hto, fwht.ifp (by rw [hi1, hinv4.1.len, hlen]; omega)])
        as ⟨w6, hs6, hfr6, hv6⟩
      step with xor_within.wspec w6 0#usize start cs (by scalar_tac)
        (by rw [(hinv4.1.trans (hs5.trans hs6)).len, hlen]; omega) as ⟨w7, hs7, hx7, hfr7⟩
      apply fft_finish wk w7 cs R mu kappa (p' + 1) f D ht hmk hcs hR1 hlen hP hfin
      refine ⟨hinv4.1.trans (hs5.trans (hs6.trans hs7)), ?_, ?_⟩
      · intro s hs
        have h := hx7 s (by omega)
        rw [Nat.zero_add] at h
        rw [h, hfr6 s (by omega), hv5 s, fwht.ifn (by omega), hinv4.2.1 s hs, hv6 s hs,
          Finset.sum_range_succ]
      · intro k hk
        rw [hfr7 k (by omega), hfr6 k (by omega), hv5 k,
          fwht.ifn (by rw [hi1, hinv4.1.len, hlen]; omega), hinv4.2.2 k (by omega)]
    · have hz : last.val = 0 := by scalar_tac
      have hPp : P = p' := by
        have a : P < p' + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ mu) (by omega)
        have b : p' ≤ P := Nat.le_of_mul_le_mul_right (by omega) hM
        omega
      subst hPp
      simp only [Std.bind_ok]
      exact fft_finish wk w4 cs R mu kappa P f D ht hmk hcs hR1 hlen hP hfin hinv4
  · have hle : O.val ≤ 2 ^ mu := by scalar_tac
    have hPp : P = 1 := by
      have a : P < 2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ mu) (by omega)
      omega
    subst hPp
    simp only [Std.bind_ok]
    exact fft_finish wk w2 cs R mu kappa 1 f D ht hmk hcs hR1 hlen hP hfin hinv1

/-! ## The claims about the encoder -/

/-- The work buffer the claims build. -/
abbrev mkWork (data : alloc.vec.Vec Std.U16) (t : engine.field.ExpLog) (skew : SkewT) : Work :=
  ⟨⟨data, t.exp, t.log⟩, skew⟩

theorem expected.spec (orig : Slice Std.U16) (j O : Std.Usize) (hO : O.val ≤ orig.val.length) :
    (if j < O then Slice.index_usize orig j else RustM.ok 0#u16) ⦃ e =>
      w e.val = if j.val < O.val then gs orig j.val else 0 ⦄ := by
  split
  · have hlt : j.val < O.val := by scalar_tac
    step as ⟨e, he⟩
    rw [fwht.ifp hlt, he, gs_index orig _ (by omega)]
  · have hge : ¬ j.val < O.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [fwht.ifn hge]
    exact w_zero

theorem keep.spec (a b : Std.U16) (holds : Bool) :
    (if a != b then RustM.ok false else RustM.ok holds) ⦃ h =>
      h = true → holds = true ∧ a = b ⦄ := by
  split
  · simp
  · rename_i hne
    simp only [WP.spec_ok]
    intro h
    exact ⟨h, UScalar.eq_of_val_eq (by simpa using hne)⟩

theorem is_codeword_polynomial_high_loop.spec (co orig : Slice Std.U16) (O c n : Std.Usize)
    (exp log : Table) (holds : Bool) (x : Std.Usize) (ht : TableSpec exp log)
    (hn : n.val ≤ 65536) (hcx : c.val ≤ x.val) (hO : O.val ≤ orig.val.length) :
    formal.environment.model.reference.is_codeword_polynomial_high_loop co orig O c n exp log holds x ⦃ r =>
      r = true → holds = true ∧ ∀ y, x.val ≤ y → y < n.val →
        novEval (gs co) co.val.length y =
          if y - c.val < O.val then gs orig (y - c.val) else 0 ⦄ := by
  unfold formal.environment.model.reference.is_codeword_polynomial_high_loop
  split
  · have hlt : x.val < n.val := by scalar_tac
    step as ⟨j, hj⟩
    step with expected.spec orig j O hO as ⟨e, he⟩
    step as ⟨i, hi⟩
    step with novel_basis_eval_loop.spec co i exp log 0#u16 0#usize ht (by simp)
      (by simp [novEval]) as ⟨i1, hi1⟩
    step with keep.spec i1 e holds as ⟨h1, hh1⟩
    step as ⟨x1, hx1⟩
    step with is_codeword_polynomial_high_loop.spec co orig O c n exp log h1 x1 ht hn (by omega)
      hO as ⟨r, hr⟩
    have hrt : r = true := by assumption
    obtain ⟨hr1, hr2⟩ := hr hrt
    obtain ⟨hh, hie⟩ := hh1 hr1
    refine ⟨hh, ?_⟩
    intro y hy1 hy2
    by_cases hyx : y = x.val
    · have hxv : i.val = x.val := cast_point x i _ (by omega) rfl hi
      rw [hxv] at hi1
      rw [hyx, ← hi1, hie, he, hj]
    · exact hr2 y (by omega) hy2
  · have hge : n.val ≤ x.val := by scalar_tac
    step*
termination_by n.val - x.val
decreasing_by scalar_decr_tac

theorem is_codeword_polynomial_high.spec (co orig : Slice Std.U16) (O c n : Std.Usize)
    (exp log : Table) (ht : TableSpec exp log) (hn : n.val ≤ 65536) (hcn : c.val ≤ n.val)
    (hO : O.val ≤ orig.val.length) :
    formal.environment.model.reference.is_codeword_polynomial_high co orig O c n exp log ⦃ r =>
      r = true → co.val.length = n.val - c.val ∧ ∀ y, c.val ≤ y → y < n.val →
        novEval (gs co) co.val.length y =
          if y - c.val < O.val then gs orig (y - c.val) else 0 ⦄ := by
  unfold formal.environment.model.reference.is_codeword_polynomial_high
  step as ⟨i1, hi1⟩
  step with is_codeword_polynomial_high_loop.spec co orig O c n exp log _ c ht hn (le_refl _) hO
    as ⟨r, hr⟩
  have hrt : r = true := by assumption
  obtain ⟨h1, h2⟩ := hr hrt
  refine ⟨?_, h2⟩
  simp only [decide_eq_true_eq] at h1
  have := congrArg UScalar.val h1
  simp only [Slice.len_val, Slice.length] at this
  omega

/-- The polynomial that `is_codeword_polynomial_high` accepts is the codeword polynomial. -/
theorem isCodeword_nov (co : Nat → GF) (v : Nat → GF) (c O n : Nat) (hn : n ≤ 65536)
    (hO : c + O ≤ n)
    (h : ∀ y, c ≤ y → y < n → novEval co (n - c) y = if y - c < O then v (y - c) else 0) :
    IsCodeword (nov co (n - c)) v c O n := by
  refine ⟨nov_degree_lt _ _ (by omega), ?_, ?_⟩
  · intro j hj
    rw [nov_eval _ _ _ (by omega), h _ (by omega) (by omega), fwht.ifp (by omega),
      Nat.add_sub_cancel_left]
  · intro x h1 h2
    rw [nov_eval _ _ _ (by omega), h _ (by omega) h2, fwht.ifn (by omega)]

theorem encode_high_evaluates_codeword_polynomial_true (input : formal.claims.inputs.EncodeHighEvaluatesCodewordPolynomial) :
    formal.claims.encode_high_evaluates_codeword_polynomial input = RustM.ok true := by
  obtain ⟨work, O, R, co, i⟩ := input
  apply ok_true
  unfold formal.claims.encode_high_evaluates_codeword_polynomial
  simp only [clone.bind_vec_clone_u16, bind_element_work_new]
  step with high_supports.spec O R as ⟨b, hb⟩
  split
  · obtain ⟨mu, c, hch⟩ := hb (by assumption)
    have hch' := hch
    obtain ⟨hO, hR, hc, hR1, hR2, hO2⟩ := hch'
    have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
    step with high_encoder_work_count.spec O R c mu hch as ⟨i2, P, hP, hP1, hP2⟩
    split
    · rename_i hlen
      simp only [Std.bind_ok]
      split
      · rename_i hiR
        step with chunk_size.spec O R c mu hch as ⟨c', hc'⟩
        subst hc'
        step with high_decoder_work_count.spec O R c' mu hch as ⟨n, kk, hsz⟩
        obtain ⟨kappa, hmk, hnk⟩ := hsz.chunks hch
        rename' c' => c
        have hiR' : i.val < R.val := by simpa using hiR
        have hlen' : work.val.length = P * 2 ^ mu := by
          have : work.val.length = i2.val := by rw [← hlen]; simp
          rw [this, hP, hc]
        have hn65 : n.val ≤ 65536 := by
          have : 2 ^ (kappa + mu) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
          rw [hnk, ← pow_add]
          exact this
        rw [hc] at hP1 hP2
        step as ⟨tables, htab⟩
        step as ⟨skew, hsk⟩
        step with is_codeword_polynomial_high.spec co.deref work.deref O c n tables.exp
          tables.log htab hn65 (by have := hsz.2.1; omega)
          (by rw [deref_val, hlen']; exact hP1) as ⟨b2, hb2⟩
        split
        · obtain ⟨hcl, hcv⟩ := hb2 (by assumption)
          have hf : IsCodeword (nov (gs co.deref) (n.val - c.val))
              (wg (mkWork work tables skew)) (2 ^ mu) O.val (2 ^ kappa * 2 ^ mu) := by
            rw [← hnk, ← hc]
            apply isCodeword_nov _ _ _ _ _ hn65 hsz.2.1
            intro y h1 h2
            have h := hcv y h1 h2
            rw [hcl] at h
            rw [h]
            by_cases hy : y - c.val < O.val
            · rw [fwht.ifp hy, fwht.ifp hy, gs_deref]
              rfl
            · rw [fwht.ifn hy, fwht.ifn hy]
          step with encode_high.spec (mkWork work tables skew) O R mu kappa P _ ⟨htab, hsk⟩ hmk
            ⟨hO, hR, rfl, by omega, hR2, by omega⟩ hlen' hP1 hP2
            (by rw [← hnk, ← hc]; exact hsz.2.1) hf as ⟨ew, hsw, hvw⟩
          step as ⟨x, hx⟩
          have hPM : 2 ^ mu ≤ P * 2 ^ mu := by
            rcases Nat.eq_zero_or_pos P with h | h
            · rw [h, Nat.zero_mul] at hP1
              omega
            · exact Nat.le_mul_of_pos_left _ h
          have hil : i.val < ew.elements.data.val.length := by
            rw [hsw.len]
            show i.val < work.val.length
            rw [hlen']
            omega
          step as ⟨i1, hi1⟩
          step with novel_basis_eval_loop.spec co.deref x tables.exp tables.log 0#u16 0#usize
            htab (by simp) (by simp [novEval]) as ⟨i3, hi3⟩
          simp only [decide_eq_true_eq]
          apply UScalar.eq_of_val_eq
          apply w_inj _ _ (by scalar_tac) (by scalar_tac)
          have hxv : x.val = i.val := cast_point i x _ (by omega) rfl hx
          rw [hi3, hi1, gv_index ew.elements.data _ hil, hxv, hcl]
          have h := hvw i.val hiR'
          rw [nov_eval _ _ _ (by omega)] at h
          exact h
        · simp
      · simp
    · simp
  · simp

theorem xor_elements_high_loop.spec (a b : Slice Std.U16) (sum : alloc.vec.Vec Std.U16)
    (i : Std.Usize) (hb : a.val.length ≤ b.val.length) (hi : i.val ≤ a.val.length)
    (hs : sum.val.length = i.val) (hinv : ∀ j < i.val, gv sum j = gs a j + gs b j) :
    formal.environment.harness.xor_elements_high_loop a b sum i ⦃ r =>
      r.val.length = a.val.length ∧ ∀ j < a.val.length, gv r j = gs a j + gs b j ⦄ := by
  unfold formal.environment.harness.xor_elements_high_loop
  dsimp only
  split
  · have hlt : i.val < a.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, _⟩
    step with alloc.vec.Vec.push_spec sum i4 (by scalar_tac) as ⟨sum1, hs1⟩
    step as ⟨i5, hi5⟩
    exact xor_elements_high_loop.spec a b sum1 i5 hb (by omega) (by rw [hs1]; simp; omega) (by
      intro j hj
      by_cases hji : j < i.val
      · rw [← hinv j hji]
        unfold gv
        rw [hs1]
        simp [List.getElem?_append_left (show j < sum.val.length by omega)]
      · have hje : j = i.val := by omega
        subst hje
        have e4 : i4 = i2 ^^^ i3 := UScalar.eq_of_val_eq hi4
        rw [← gs_index a _ hlt, ← gs_index b _ (by omega), ← hi2, ← hi3, ← w_xor_u16, ← e4]
        unfold gv
        rw [hs1]
        simp [← hs])
  · have he : i.val = a.val.length := by scalar_tac
    step*
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

theorem encode_high_is_linear_true (input : formal.claims.inputs.EncodeHighIsLinear) :
    formal.claims.encode_high_is_linear input = RustM.ok true := by
  obtain ⟨a, b, O, R, i⟩ := input
  apply ok_true
  unfold formal.claims.encode_high_is_linear
  simp only [clone.bind_vec_clone_u16, bind_element_work_new]
  step with high_supports.spec O R as ⟨b1, hb⟩
  split
  · obtain ⟨mu, c, hch⟩ := hb (by assumption)
    have hch' := hch
    obtain ⟨hO, hR, hc, hR1, hR2, hO2⟩ := hch'
    have hM : 0 < 2 ^ mu := Nat.two_pow_pos mu
    have h16 := hch.mu_le
    step with high_encoder_work_count.spec O R c mu hch as ⟨i2, P, hP, hP1, hP2⟩
    split
    · rename_i hlen
      split
      · rename_i hlenb
        simp only [Std.bind_ok]
        split
        · rename_i hiR
          have hiR' : i.val < R.val := by simpa using hiR
          have hla : a.val.length = P * 2 ^ mu := by
            have : a.val.length = i2.val := by rw [← hlen]; simp
            rw [this, hP, hc]
          have hlb : b.val.length = a.val.length := by
            have := congrArg UScalar.val hlenb
            simpa using this
          rw [hc] at hP1 hP2
          have hNe : 2 ^ (16 - mu) * 2 ^ mu = 65536 := by
            rw [← pow_add, Nat.sub_add_cancel h16]
            rfl
          have hPM : 2 ^ mu ≤ P * 2 ^ mu := by
            rcases Nat.eq_zero_or_pos P with h | h
            · rw [h, Nat.zero_mul] at hP1
              omega
            · exact Nat.le_mul_of_pos_left _ h
          step as ⟨tables, htab⟩
          step as ⟨skew, hsk⟩
          step with xor_elements_high_loop.spec a.deref b.deref (alloc.vec.Vec.new Std.U16)
            0#usize (by rw [deref_val, deref_val, hlb]) (by simp) (by simp)
            (by intro j hj; simp at hj) as ⟨sum, hsl, hsv⟩
          rw [deref_val] at hsl hsv
          obtain ⟨fa, hfa⟩ := codeword_exists (wg (mkWork a tables skew)) (2 ^ mu) O.val
            (2 ^ (16 - mu) * 2 ^ mu) (by omega) (by omega)
          obtain ⟨fb, hfb⟩ := codeword_exists (wg (mkWork b tables skew)) (2 ^ mu) O.val
            (2 ^ (16 - mu) * 2 ^ mu) (by omega) (by omega)
          have hfs : IsCodeword (fa + fb) (wg (mkWork sum tables skew)) (2 ^ mu) O.val
              (2 ^ (16 - mu) * 2 ^ mu) := by
            apply (codeword_add fa fb _ _ _ _ _ hfa hfb).congr
            intro j hj
            show gv a j + gv b j = gv sum j
            rw [hsv j (by omega), gs_deref, gs_deref]
          have hchunk : Chunk O.val R.val (2 ^ mu) mu := ⟨hO, hR, rfl, by omega, hR2, by omega⟩
          step with encode_high.spec (mkWork a tables skew) O R mu (16 - mu) P fa ⟨htab, hsk⟩
            (by omega) hchunk hla hP1 hP2 (by omega) hfa as ⟨ea, hsa, hva⟩
          step with encode_high.spec (mkWork b tables skew) O R mu (16 - mu) P fb ⟨htab, hsk⟩
            (by omega) hchunk (by rw [← hla]; exact hlb) hP1 hP2 (by omega) hfb
            as ⟨eb, hsb, hvb⟩
          step with encode_high.spec (mkWork sum tables skew) O R mu (16 - mu) P (fa + fb)
            ⟨htab, hsk⟩ (by omega) hchunk (by rw [← hla]; exact hsl) hP1 hP2 (by omega) hfs
            as ⟨es, hss, hvs⟩
          have hia : i.val < ea.elements.data.val.length := by
            rw [hsa.len]
            show i.val < a.val.length
            omega
          have hib : i.val < eb.elements.data.val.length := by
            rw [hsb.len]
            show i.val < b.val.length
            omega
          have his : i.val < es.elements.data.val.length := by
            rw [hss.len]
            show i.val < sum.val.length
            omega
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6, _⟩
          have e6 : i6 = i4 ^^^ i5 := UScalar.eq_of_val_eq hi6
          simp only [decide_eq_true_eq]
          apply UScalar.eq_of_val_eq
          apply w_inj _ _ (by scalar_tac) (by scalar_tac)
          rw [e6, w_xor_u16, hi3, hi4, hi5, gv_index _ _ his, gv_index _ _ hia, gv_index _ _ hib]
          have h1 := hvs i.val hiR'
          have h2 := hva i.val hiR'
          have h3 := hvb i.val hiR'
          rw [Polynomial.eval_add] at h1
          exact h1.trans (by rw [← h2, ← h3]; rfl)
        · simp
      · simp
    · simp
  · simp

end
end
end commonware_verification_reed_solomon.high_encode
