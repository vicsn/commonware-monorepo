module
public import CommonwareReedSolomon.Transform
public import CommonwareReedSolomon.Derivative
public import Mathlib.Data.Nat.Log

/-! # The work buffer of the low-rate schedules

What the operations of `formal/environment/model/rate.rs` do to shards of one element each, the chunk size
`next_power_of_two` and the received flags. `EncodeLow.lean`, `LocatorLow.lean` and
`DecodeLow.lean` build on these. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.low
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel commonware_verification_reed_solomon.transform
open commonware_verification_reed_solomon.novel_derivative
open formal.environment.model.rate.ElementWork.Insts formal.environment.model.rate.Flags.Insts
@[expose] public section
noncomputable section

/-! ## The chunk size -/

/-- The smallest power of two that is at least `n`. -/
def np2 (n : Nat) : Nat := 2 ^ Nat.clog 2 n

theorem np2_eq (n k : Nat) (h1 : n ≤ 2 ^ k) (h2 : k = 0 ∨ 2 ^ (k - 1) < n) : 2 ^ k = np2 n := by
  unfold np2
  have a : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by decide)).2 h1
  have b : k ≤ Nat.clog 2 n := by
    rcases h2 with h2 | h2
    · omega
    · have := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).2 h2
      omega
  rw [Nat.le_antisymm a b]

theorem le_np2 (n : Nat) : n ≤ np2 n := Nat.le_pow_clog (by decide) n

theorem np2_pos (n : Nat) : 0 < np2 n := Nat.pos_of_ne_zero (by unfold np2; positivity)

theorem np2_lt (n : Nat) (h : 1 ≤ n) : np2 n < 2 * n := by
  unfold np2
  by_cases h1 : n = 1
  · subst h1
    simp
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n) (by omega)
    have hp := Nat.clog_pos (b := 2) (n := n) (by decide) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
    rw [hj] at this ⊢
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at this
    rw [Nat.pow_succ]
    omega

theorem np2_le_of_le_pow (n k : Nat) (h : n ≤ 2 ^ k) : np2 n ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) ((Nat.clog_le_iff_le_pow (by decide)).2 h)

theorem next_power_of_two_loop.spec (n power : Std.Usize) (j : Nat) (hn : n.val ≤ 65536)
    (hj : j ≤ 16) (hp : power.val = 2 ^ j) (hlow : j = 0 ∨ 2 ^ (j - 1) < n.val) :
    rate.schedule.next_power_of_two_loop n power ⦃ r => r.val = np2 n.val ⦄ := by
  unfold rate.schedule.next_power_of_two_loop
  have hnb := numBits_ge
  split
  · have hlt : power.val < n.val := by scalar_tac
    have hj16 : j < 16 := by
      rcases Nat.lt_or_ge j 16 with h | h
      · exact h
      · have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
        omega
    have h2 : 2 ^ (j + 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsz := usize_size_ge
    step as ⟨p1, hp1, _⟩
    have hp1' : p1.val = 2 ^ (j + 1) := by
      rw [hp1, Nat.shiftLeft_eq, hp, Nat.pow_one, ← Nat.pow_succ]
      exact Nat.mod_eq_of_lt (by omega)
    exact next_power_of_two_loop.spec n p1 (j + 1) hn (by omega) hp1' (by
      right
      rw [Nat.add_sub_cancel, ← hp]
      exact hlt)
  · have hge : n.val ≤ power.val := by scalar_tac
    step*
    rw [hp]
    exact np2_eq _ _ (by omega) hlow
termination_by 16 - j
decreasing_by omega

/-- Production's `next_power_of_two` returns the smallest power of two at least `n`. -/
@[step] theorem next_power_of_two.spec (n : Std.Usize) (hn : n.val ≤ 65536) :
    rate.schedule.next_power_of_two n ⦃ r => r.val = np2 n.val ⦄ :=
  next_power_of_two_loop.spec n 1#usize 0 hn (by omega) (by simp) (Or.inl rfl)

/-! ## The received flags -/

/-- The `Received` instance of the flags. -/
abbrev RInst :=
  Commonware_verification_reed_solomonRateScheduleReceived

/-- Whether position `i` holds a received shard. -/
def flag (f : formal.environment.model.rate.Flags) (i : Nat) : Bool :=
  decide (i < f.data.val.length) && f.data.val[i]!

@[step] theorem received.spec (f : formal.environment.model.rate.Flags) (i : Std.Usize) :
    RInst.received f i ⦃ b => b = flag f i.val ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleReceived.received
    f i ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleReceived.received
  dsimp only
  split
  · have hlt : i.val < f.data.val.length := by scalar_tac
    step as ⟨b, hb⟩
    unfold flag
    simp [hlt, hb]
  · have hge : ¬ i.val < f.data.val.length := by scalar_tac
    step*
    unfold flag
    simp [hge]

/-- The known positions of the low-rate decoding domain `0..stop`: those that hold a received
shard and the padding `oc..c` of the originals, which holds zeros. -/
def known (f : formal.environment.model.rate.Flags) (oc c stop : Nat) : Finset Nat :=
  (Finset.range stop).filter (fun i => flag f i = true ∨ (oc ≤ i ∧ i < c))

/-- The erased positions among the `n` of the decoding transform: all that are not known. -/
def erasedLow (f : formal.environment.model.rate.Flags) (oc c stop n : Nat) : Finset Nat :=
  Finset.range n \ known f oc c stop

theorem mem_known (f : formal.environment.model.rate.Flags) (oc c stop i : Nat) :
    i ∈ known f oc c stop ↔ i < stop ∧ (flag f i = true ∨ (oc ≤ i ∧ i < c)) := by
  simp [known]

theorem mem_erasedLow (f : formal.environment.model.rate.Flags) (oc c stop n i : Nat) :
    i ∈ erasedLow f oc c stop n ↔
      i < n ∧ ¬ (i < stop ∧ (flag f i = true ∨ (oc ≤ i ∧ i < c))) := by
  simp [erasedLow, known]

/-! ## The work buffer -/

/-- The work buffer of one element per shard. -/
abbrev Work := formal.environment.model.rate.ElementWork

/-- The `Work` instance of the element model. -/
abbrev WInst :=
  Commonware_verification_reed_solomonRateScheduleWork

/-- Shard `i` of the work buffer, as a field element. -/
def gw (e : Work) (i : Nat) : GF := g e.elements i

/-- The tables, the skew table and the number of shards are unchanged. -/
def SameW (e r : Work) : Prop :=
  r.elements.data.val.length = e.elements.data.val.length ∧ r.elements.exp = e.elements.exp ∧
    r.elements.log = e.elements.log ∧ r.skew = e.skew

theorem SameW.refl (e : Work) : SameW e e := ⟨rfl, rfl, rfl, rfl⟩

theorem SameW.trans {a b c : Work} (h1 : SameW a b) (h2 : SameW b c) : SameW a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The tables of a work buffer are production's. -/
def Good (e : Work) : Prop :=
  TableSpec e.elements.exp e.elements.log ∧ SkewSpec e.elements.log e.skew

theorem SameW.good {e r : Work} (h : SameW e r) (hg : Good e) : Good r := by
  unfold Good
  rw [h.2.1, h.2.2.1, h.2.2.2]
  exact hg

@[step] theorem shard_count.spec (e : Work) :
    WInst.shard_count e ⦃ r => r.val = e.elements.data.val.length ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.shard_count
    e ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.shard_count
  step*

theorem zero_range_loop.spec (data : Slice Std.U16) (stop i : Std.Usize)
    (hs : stop.val ≤ data.val.length) :
    formal.environment.model.rate.zero_range_loop data stop i ⦃ r =>
      r.val.length = data.val.length ∧
      (∀ k, i.val ≤ k → k < stop.val → gs r k = 0) ∧
      ∀ k, (k < i.val ∨ stop.val ≤ k) → gs r k = gs data k ⦄ := by
  unfold formal.environment.model.rate.zero_range_loop
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨s, hs1⟩
    step as ⟨i1, hi1⟩
    step with zero_range_loop.spec s stop i1 (by rw [hs1]; simpa using hs) as ⟨r, hl, hz, hf⟩
    rw [hs1] at hl hf
    refine ⟨by simpa using hl, ?_, ?_⟩
    · intro k hk1 hk2
      by_cases hki : k = i.val
      · rw [hf k (by omega), hki, gs_set_eq _ _ _ (by omega)]
        exact w_zero
      · exact hz k (by omega) hk2
    · intro k hk
      rw [hf k (by omega), gs_set_ne _ _ _ _ (by omega)]
  · have hge : stop.val ≤ i.val := by scalar_tac
    step*
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

theorem gs_slice (v : alloc.vec.Vec Std.U16) (k : Nat) : gs v.slice k = gv v k := rfl

/-- `zero` zeroes shards `start..stop` and leaves the others. -/
theorem zero.spec (e : Work) (start stop : Std.Usize)
    (hs : stop.val ≤ e.elements.data.val.length) :
    WInst.zero e start stop ⦃ o => SameW e o ∧
      (∀ k, start.val ≤ k → k < stop.val → gw o k = 0) ∧
      ∀ k, (k < start.val ∨ stop.val ≤ k) → gw o k = gw e k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.zero
    e start stop ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.zero
  simp only [alloc.vec.Vec.deref_mut, lift]
  step with zero_range_loop.spec e.elements.data.slice stop start hs as ⟨r, hl, hz, hf⟩
  exact ⟨⟨hl, rfl, rfl, rfl⟩, hz, hf⟩

/-- `clear` zeroes shard `i`. -/
theorem clear.spec (e : Work) (i : Std.Usize) (hi : i.val < e.elements.data.val.length) :
    WInst.clear e i ⦃ o =>
      SameW e o ∧ gw o i.val = 0 ∧ ∀ k, k ≠ i.val → gw o k = gw e k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.clear
    e i ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.clear
  step as ⟨x, back, hx, hback⟩
  subst hback
  refine ⟨⟨by simp, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show gv _ _ = _
    rw [gv_set_eq _ _ _ hi]
    exact w_zero
  · intro k hk
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ hk]

/-- `mul` multiplies shard `i` by the element with logarithm `l`. -/
theorem mul.spec (e : Work) (i : Std.Usize) (l : Std.U16) (hg : Good e)
    (hi : i.val < e.elements.data.val.length) :
    WInst.mul e i l ⦃ o => SameW e o ∧ gw o i.val = gx l.val * gw e i.val ∧
      ∀ k, k ≠ i.val → gw o k = gw e k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.mul
    e i l ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.mul
  step as ⟨value, hvalue⟩
  step with mul.gspec value l e.elements.exp e.elements.log hg.1 as ⟨p, hp⟩
  step as ⟨x, back, hx, hback⟩
  subst hback
  refine ⟨⟨by simp, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show gv _ _ = _
    rw [gv_set_eq _ _ _ hi, w_mul p value l.val hp, hvalue, gv_index _ _ hi]
    rfl
  · intro k hk
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ hk]

theorem copy_range_loop.spec (data : Slice Std.U16) (src dest count i : Std.Usize)
    (hi : i.val ≤ count.val) (hsd : src.val + count.val ≤ dest.val)
    (hd : dest.val + count.val ≤ data.val.length) :
    formal.environment.model.rate.copy_range_loop data src dest count i ⦃ r =>
      r.val.length = data.val.length ∧
      (∀ j, i.val ≤ j → j < count.val → gs r (dest.val + j) = gs data (src.val + j)) ∧
      ∀ k, (k < dest.val + i.val ∨ dest.val + count.val ≤ k) → gs r k = gs data k ⦄ := by
  unfold formal.environment.model.rate.copy_range_loop
  split
  · have hlt : i.val < count.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨value, hvalue⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, hs1⟩
    step as ⟨i3, hi3⟩
    step with copy_range_loop.spec s src dest count i3 (by omega) hsd
      (by rw [hs1]; simpa using hd) as ⟨r, hl, hc, hf⟩
    rw [hs1] at hl hc hf
    refine ⟨by simpa using hl, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i.val
      · rw [hf _ (by omega), hji, ← hi2, gs_set_eq _ _ _ (by omega), hvalue,
          gs_index _ _ (by omega), hi1]
      · rw [hc j (by omega) hj2, gs_set_ne _ _ _ _ (by omega)]
    · intro k hk
      rw [hf k (by omega), gs_set_ne _ _ _ _ (by omega)]
  · have hge : count.val ≤ i.val := by scalar_tac
    step*
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- `copy_within` copies shards `src..src + count` to a range that starts after them. -/
theorem copy_within.spec (e : Work) (src dest count : Std.Usize)
    (hsd : src.val + count.val ≤ dest.val)
    (hd : dest.val + count.val ≤ e.elements.data.val.length) :
    WInst.copy_within e src dest count ⦃ o => SameW e o ∧
      (∀ j < count.val, gw o (dest.val + j) = gw e (src.val + j)) ∧
      ∀ k, (k < dest.val ∨ dest.val + count.val ≤ k) → gw o k = gw e k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.copy_within
    e src dest count ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.copy_within
  simp only [alloc.vec.Vec.deref_mut, lift]
  step with copy_range_loop.spec e.elements.data.slice src dest count 0#usize (by simp) hsd hd
    as ⟨r, hl, hc, hf⟩
  exact ⟨⟨hl, rfl, rfl, rfl⟩, fun j hj => hc j (by simp) hj,
    fun k hk => hf k (by simpa using hk)⟩

/-- `fft` evaluates the block's polynomial at the points `delta + t`. -/
theorem fft.spec (e : Work) (pos size trunc delta : Std.Usize) (k : Nat) (hg : Good e)
    (hk : k ≤ 16) (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ e.elements.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536) :
    WInst.fft e pos size trunc delta ⦃ o => SameW e o ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → gw o i = gw e i) ∧
      ∀ t < trunc.val,
        gw o (pos.val + t) =
          novEval (fun j => gw e (pos.val + j)) size.val (delta.val + t) ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.fft
    e pos size trunc delta ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.fft
  step with transform.fft.spec e.elements e.skew pos size trunc delta k hg.1 hg.2 hk hsize htr
    hlen hdel hbound as ⟨o, hs, hf, hv⟩
  exact ⟨⟨hs.1, hs.2.1, hs.2.2, rfl⟩, hf, hv⟩

/-- `ifft` interpolates the block's values at the points `delta + t`. -/
theorem ifft.spec (e : Work) (pos size trunc delta : Std.Usize) (k : Nat) (hg : Good e)
    (hk : k ≤ 16) (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ e.elements.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536)
    (hz : ∀ t, trunc.val ≤ t → t < size.val → gw e (pos.val + t) = 0) :
    WInst.ifft e pos size trunc delta ⦃ o => SameW e o ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → gw o i = gw e i) ∧
      ∀ t < size.val,
        novEval (fun j => gw o (pos.val + j)) size.val (delta.val + t) =
          gw e (pos.val + t) ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.ifft
    e pos size trunc delta ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.ifft
  step with transform.ifft.spec e.elements e.skew pos size trunc delta k hg.1 hg.2 hk hsize htr
    hlen hdel hbound hz as ⟨o, hs, hf, hv⟩
  exact ⟨⟨hs.1, hs.2.1, hs.2.2, rfl⟩, hf, hv⟩

/-- `formal_derivative` adds to every coefficient its coefficient in the derivative. -/
theorem formal_derivative.spec (e : Work) (hn : e.elements.data.val.length ≤ 65536) :
    WInst.formal_derivative e ⦃ o => SameW e o ∧
      ∀ k < e.elements.data.val.length,
        gw o k = gw e k + derivCoeff (gw e) e.elements.data.val.length k ⦄ := by
  show Commonware_verification_reed_solomonRateScheduleWork.formal_derivative
    e ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonRateScheduleWork.formal_derivative
  step with derivative.formal_derivative.spec e.elements hn as ⟨o, h1, h2, h3, h4⟩
  exact ⟨⟨h3, h1, h2, rfl⟩, h4⟩

end
end
end commonware_verification_reed_solomon.low
