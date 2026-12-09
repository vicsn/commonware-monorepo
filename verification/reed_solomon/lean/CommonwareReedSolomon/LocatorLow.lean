module
public import CommonwareReedSolomon.LowBase
public import CommonwareReedSolomon.Fwht
public import CommonwareReedSolomon.ErasureLocator

/-! # The logarithm of the low-rate erasure locator

The low-rate decoder marks the known positions, sums the logarithms of `i ^^^ j` over the known
`j` other than `i` and negates the sum. The product of `w i + w j` over all other points of a
subspace is one, so the negated sum is the logarithm of the product over the erased positions.
Both ways production computes it are covered: through the Walsh transform and directly on short
domains. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.low_locator
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.walsh commonware_verification_reed_solomon.locator
open commonware_verification_reed_solomon.locator_field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.fwht commonware_verification_reed_solomon.low
open Finset Polynomial
@[expose] public section

/-! ## The product over a whole subspace -/

/-- The product of `w i + w j` over the other points `j` of the subspace of size `2^k` is one:
it is the derivative of the subspace polynomial. -/
theorem locProd_range (k : Nat) (hk : k ≤ 16) (i : Nat) (hi : i < 2 ^ k) :
    locProd (range (2 ^ k)) i = 1 := by
  have h := erasure_locator.loc_derivative_eval (range (2 ^ k)) i (mem_range.2 hi)
  have e : erasure_locator.loc (range (2 ^ k)) = novel.Wp k := rfl
  rw [e, novel.Wp_derivative k hk, eval_one] at h
  exact h.symm

/-- The products over a set of points of the subspace and over its complement are inverse. -/
theorem locProd_compl (k : Nat) (hk : k ≤ 16) (K : Finset Nat) (hK : ∀ j ∈ K, j < 2 ^ k)
    (i : Nat) (hi : i < 2 ^ k) :
    locProd K i * locProd (range (2 ^ k) \ K) i = 1 := by
  rw [← locProd_range k hk i hi]
  unfold locProd
  have hd : Disjoint (K.erase i) ((range (2 ^ k) \ K).erase i) := by
    rw [disjoint_left]
    intro a ha hb
    exact (mem_sdiff.1 (mem_erase.1 hb).2).2 (mem_erase.1 ha).2
  rw [← prod_union hd]
  apply prod_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_union, mem_erase, mem_sdiff, mem_range]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, hK a h.2⟩
    · exact ⟨h.1, h.2.1⟩
  · intro h
    by_cases c : a ∈ K
    · exact Or.inl ⟨h.1, c⟩
    · exact Or.inr ⟨h.1, h.2, c⟩

/-- `GF_MODULUS` minus a number congruent to the sum of the logarithms of `i ^^^ j` over the
known `j` other than `i` is the logarithm of the product over the other positions. -/
theorem gx_neg_locator (k : Nat) (hk : k ≤ 16) (exp log : Table) (h : TableSpec exp log)
    (K : Finset Nat) (hK : ∀ j ∈ K, j < 2 ^ k) (i : Nat) (hi : i < 2 ^ k) (v : Nat)
    (hv' : v ≤ 65535) (hv : (v : Z) = ∑ j ∈ K.erase i, logZ log (i ^^^ j)) :
    gx (65535 - v) = locProd (range (2 ^ k) \ K) i := by
  have hp : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (by decide) hk
  rw [gx_inv v hv',
    gx_locator exp log h K (fun j hj => by have := hK j hj; omega) i (by omega) v hv]
  exact inv_eq_of_mul_eq_one_right (locProd_compl k hk K hK i hi)

/-! ## The indicator of the known positions -/

theorem indicator_low_loop.spec (L : Nat) (erasures : Slice Std.U16) (oc : Std.Usize)
    (f : formal.environment.model.rate.Flags) (c stop i : Std.Usize) (hL : erasures.val.length = L)
    (hs : stop.val ≤ L) (hi : i.val ≤ stop.val)
    (hinv : ∀ x < L, sget erasures x
      = if x < i.val ∧ (flag f x = true ∨ (oc.val ≤ x ∧ x < c.val)) then 1 else 0) :
    rate.schedule.indicator_low_loop RInst erasures oc f c stop i ⦃ r =>
      r.val.length = L ∧
      ∀ x < L, sget r x = if x ∈ known f oc.val c.val stop.val then 1 else 0 ⦄ := by
  unfold rate.schedule.indicator_low_loop
  have hset : (flag f i.val = true ∨ (oc.val ≤ i.val ∧ i.val < c.val)) → i.val < L →
      ∀ x < L, sget (erasures.set i 1#u16) x
        = if x < i.val + 1 ∧ (flag f x = true ∨ (oc.val ≤ x ∧ x < c.val)) then 1
          else 0 := by
    intro hc hlt x hx
    rw [sget_set _ _ _ _ (by omega)]
    by_cases e : x = i.val
    · rw [ifp e, ifp ⟨by omega, by rw [e]; exact hc⟩]
      rfl
    · rw [ifn e, hinv x hx]
      apply if_congr _ rfl rfl
      constructor
      · exact fun p => ⟨by omega, p.2⟩
      · exact fun p => ⟨by omega, p.2⟩
  have hkeep : ¬ (flag f i.val = true ∨ (oc.val ≤ i.val ∧ i.val < c.val)) →
      ∀ x < L, sget erasures x
        = if x < i.val + 1 ∧ (flag f x = true ∨ (oc.val ≤ x ∧ x < c.val)) then 1
          else 0 := by
    intro hc x hx
    rw [hinv x hx]
    apply if_congr _ rfl rfl
    constructor
    · exact fun p => ⟨by omega, p.2⟩
    · intro p
      refine ⟨?_, p.2⟩
      by_contra hn
      have e : x = i.val := by omega
      rw [e] at p
      exact hc p.2
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hbt : flag f i.val = true := by rwa [← hb]
      step as ⟨e1, he1⟩
      step as ⟨i1, hi1⟩
      subst he1
      refine indicator_low_loop.spec L _ oc f c stop i1 (by simpa using hL) hs (by omega) ?_
      rw [hi1]
      exact hset (Or.inl hbt) (by omega)
    · have hbf : ¬ flag f i.val = true := by rwa [← hb]
      split
      · have h1 : oc.val ≤ i.val := by scalar_tac
        split
        · have h2 : i.val < c.val := by scalar_tac
          step as ⟨e1, he1⟩
          step as ⟨i1, hi1⟩
          subst he1
          refine indicator_low_loop.spec L _ oc f c stop i1 (by simpa using hL) hs (by omega) ?_
          rw [hi1]
          exact hset (Or.inr ⟨h1, h2⟩) (by omega)
        · have h2 : ¬ i.val < c.val := by scalar_tac
          simp only [Std.bind_ok]
          step as ⟨i1, hi1⟩
          refine indicator_low_loop.spec L erasures oc f c stop i1 hL hs (by omega) ?_
          rw [hi1]
          exact hkeep (fun p => p.elim hbf (fun q => h2 q.2))
      · have h1 : ¬ oc.val ≤ i.val := by scalar_tac
        simp only [Std.bind_ok]
        step as ⟨i1, hi1⟩
        refine indicator_low_loop.spec L erasures oc f c stop i1 hL hs (by omega) ?_
        rw [hi1]
        exact hkeep (fun p => p.elim hbf (fun q => h1 q.1))
  · have hge : stop.val ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro x hx
    rw [hinv x hx]
    apply if_congr _ rfl rfl
    rw [mem_known]
    constructor
    · exact fun p => ⟨by omega, p.2⟩
    · exact fun p => ⟨by omega, p.2⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- `indicator_low` marks the known positions of the domain in a zeroed buffer. -/
theorem indicator_low.spec (erasures : Slice Std.U16) (oc rc : Std.Usize)
    (f : formal.environment.model.rate.Flags) (hoc : oc.val ≤ 65536)
    (hz : ∀ j < erasures.val.length, sget erasures j = 0)
    (hend : np2 oc.val + rc.val ≤ erasures.val.length) :
    rate.schedule.indicator_low RInst erasures oc rc f ⦃ r =>
      r.1.val = np2 oc.val + rc.val ∧ r.2.val.length = erasures.val.length ∧
      ∀ x < erasures.val.length, sget r.2 x
        = if x ∈ known f oc.val (np2 oc.val) (np2 oc.val + rc.val) then 1 else 0 ⦄ := by
  unfold rate.schedule.indicator_low
  step as ⟨c, hc⟩
  have hlen : erasures.val.length ≤ Usize.max := by scalar_tac
  step as ⟨stop, hstop⟩
  step with indicator_low_loop.spec erasures.val.length erasures oc f c stop 0#usize rfl
    (by omega) (by simp) (by intro x hx; rw [hz x hx, ifn (by simp)]) as ⟨r, hr1, hr2⟩
  refine ⟨by omega, hr1, ?_⟩
  rw [hstop, hc] at hr2
  exact hr2

/-! ## Negation -/

theorem negate_logs_loop.spec (logs0 logs : Slice Std.U16) (stop i : Std.Usize)
    (hL : logs.val.length = logs0.val.length) (hs : stop.val ≤ logs0.val.length)
    (hi : i.val ≤ stop.val)
    (hinv : ∀ x < logs0.val.length, sget logs x
      = if x < i.val then 65535 - sget logs0 x else sget logs0 x) :
    rate.schedule.negate_logs_loop logs stop i ⦃ r =>
      r.val.length = logs0.val.length ∧
      ∀ x < logs0.val.length, sget r x
        = if x < stop.val then 65535 - sget logs0 x else sget logs0 x ⦄ := by
  unfold rate.schedule.negate_logs_loop
  simp only [engine.field.GF_MODULUS]
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨value, hvalue⟩
    step as ⟨n, hn⟩
    step as ⟨s, hs1⟩
    step as ⟨i1, hi1⟩
    subst hs1
    refine negate_logs_loop.spec logs0 _ stop i1 (by simpa using hL) hs (by omega) ?_
    intro x hx
    rw [sget_set _ _ _ _ (by omega), hi1]
    by_cases e : x = i.val
    · rw [ifp e, ifp (by omega), hn, hvalue, sget_index _ _ (by omega), e, hinv _ (by omega),
        ifn (by omega)]
    · rw [ifn e, hinv x hx]
      apply if_congr _ rfl rfl
      omega
  · have hge : stop.val ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro x hx
    rw [hinv x hx]
    apply if_congr _ rfl rfl
    omega
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

/-- `negate_logs` replaces the first `stop` entries by `GF_MODULUS` minus them. -/
theorem negate_logs.spec (logs : Slice Std.U16) (stop : Std.Usize)
    (hs : stop.val ≤ logs.val.length) :
    rate.schedule.negate_logs logs stop ⦃ r =>
      r.val.length = logs.val.length ∧
      ∀ x < logs.val.length, sget r x
        = if x < stop.val then 65535 - sget logs x else sget logs x ⦄ := by
  unfold rate.schedule.negate_logs
  step*
  exact negate_logs_loop.spec logs logs stop 0#usize rfl hs (by simp)
    (by intro x _; rw [ifn (by simp)])

/-! ## The locator through the Walsh transform -/

/-- `locator_low` leaves at every position of the domain the logarithm of the product of
`w i + w j` over the erased positions `j` other than `i`. -/
theorem locator_low.spec (k : Nat) (erasures kernel : Slice Std.U16) (oc rc : Std.Usize)
    (f : formal.environment.model.rate.Flags) (exp log : Table) (ht : TableSpec exp log) (hk : k ≤ 16)
    (hoc : oc.val ≤ 65536) (hL : erasures.val.length = 2 ^ k)
    (hz : ∀ j < 2 ^ k, sget erasures j = 0) (hKl : kernel.val.length = 2 ^ k)
    (hK : ∀ j < 2 ^ k, zf kernel j = 2 ^ (16 - k) * wht k (logZ log) j)
    (hend : np2 oc.val + rc.val ≤ 2 ^ k) :
    formal.environment.model.rate.locator_low erasures oc rc f kernel ⦃ r =>
      r.val.length = 2 ^ k ∧
      ∀ i < np2 oc.val + rc.val, gx (sget r i)
        = locProd (erasedLow f oc.val (np2 oc.val) (np2 oc.val + rc.val) (2 ^ k)) i ⦄ := by
  unfold formal.environment.model.rate.locator_low
  step with indicator_low.spec erasures oc rc f hoc (by rw [hL]; exact hz) (by omega)
    as ⟨stop, e1, hp1, hp2, hp3⟩
  rw [hL] at hp2 hp3
  step with convolve.spec k e1 kernel stop hk hp2 hKl (by omega) as ⟨e2, he2l, he2⟩
  step with negate_logs.spec e2 stop (by omega) as ⟨r, hrl, hr⟩
  rw [he2l] at hrl hr
  refine ⟨hrl, ?_⟩
  intro i hi
  have hi' : i < 2 ^ k := by omega
  rw [hr i hi', ifp (by omega)]
  have hsum : zf e2 i = ∑ j ∈ (known f oc.val (np2 oc.val) (np2 oc.val + rc.val)).erase i,
      logZ log (i ^^^ j) := by
    rw [he2 i hi']
    apply convolve_indicator k stop.val hk (logZ log) (zf kernel) (zf e1) (logZ_zero log) hK _ _ _
      i hi'
    · intro j hj
      rw [mem_known] at hj
      omega
    · intro j hj
      unfold zf
      rw [hp3 j hj]
      split <;> simp
  have hle : sget e2 i ≤ 65535 := by have := sget_lt e2 i; omega
  exact gx_neg_locator k hk exp log ht _ (fun j hj => by rw [mem_known] at hj; omega) i hi' _ hle
    hsum

/-! ## The locator on short domains -/

theorem known_succ_pos (f : formal.environment.model.rate.Flags) (oc c i : Nat)
    (h : flag f i = true ∨ (oc ≤ i ∧ i < c)) :
    known f oc c (i + 1) = insert i (known f oc c i) := by
  ext a
  simp only [mem_insert, mem_known]
  constructor
  · intro p
    by_cases e : a = i
    · exact Or.inl e
    · exact Or.inr ⟨by omega, p.2⟩
  · rintro (p | p)
    · rw [p]
      exact ⟨by omega, h⟩
    · exact ⟨by omega, p.2⟩

theorem known_succ_neg (f : formal.environment.model.rate.Flags) (oc c i : Nat)
    (h : ¬ (flag f i = true ∨ (oc ≤ i ∧ i < c))) :
    known f oc c (i + 1) = known f oc c i := by
  ext a
  simp only [mem_known]
  constructor
  · intro p
    refine ⟨?_, p.2⟩
    by_contra hn
    have e : a = i := by omega
    rw [e] at p
    exact h p.2
  · exact fun p => ⟨by omega, p.2⟩

theorem not_mem_known (f : formal.environment.model.rate.Flags) (oc c i : Nat) : i ∉ known f oc c i := by
  rw [mem_known]
  omega

/-- The first `count` listed positions. -/
def klist (l : List Std.Usize) (count : Nat) : List Nat := (l.take count).map (fun x => x.val)

theorem klist_set (l : List Std.Usize) (count : Nat) (i : Std.Usize) (h : count < l.length) :
    klist (l.set count i) (count + 1) = klist l count ++ [i.val] := by
  unfold klist
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.take_set_of_le (Nat.le_refl _)]
  simp

theorem known_positions_loop.spec (known : Array Std.Usize 32#usize) (stop oc c : Std.Usize)
    (f : formal.environment.model.rate.Flags) (count i : Std.Usize) (hs : stop.val ≤ 32)
    (hi : i.val ≤ stop.val) (hc : count.val ≤ i.val)
    (hnd : (klist known.val count.val).Nodup)
    (hfs : (klist known.val count.val).toFinset = low.known f oc.val c.val i.val) :
    rate.schedule.known_positions_loop RInst known stop oc c f count i ⦃ r =>
      r.1.val ≤ stop.val ∧ (klist r.2.val r.1.val).Nodup ∧
      (klist r.2.val r.1.val).toFinset = low.known f oc.val c.val stop.val ⦄ := by
  unfold rate.schedule.known_positions_loop
  have hlen : known.val.length = 32 := by simp
  have hadd : (flag f i.val = true ∨ (oc.val ≤ i.val ∧ i.val < c.val)) →
      i.val < stop.val →
      (klist (known.set count i).val (count.val + 1)).Nodup ∧
      (klist (known.set count i).val (count.val + 1)).toFinset
        = low.known f oc.val c.val (i.val + 1) := by
    intro hc1 hlt
    have e : (known.set count i).val = known.val.set count.val i := by simp
    rw [e, klist_set _ _ _ (by omega), known_succ_pos f _ _ _ hc1, ← hfs]
    have hni : i.val ∉ klist known.val count.val := by
      intro hm
      have : i.val ∈ (klist known.val count.val).toFinset := List.mem_toFinset.2 hm
      rw [hfs] at this
      exact not_mem_known f _ _ _ this
    constructor
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      exact fun e => hni (e ▸ ha)
    · ext a
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, mem_union,
        mem_insert, List.mem_toFinset]
      tauto
  split
  · have hlt : i.val < stop.val := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hbt : flag f i.val = true := by rwa [← hb]
      step as ⟨a, ha⟩
      step as ⟨count2, hcount2⟩
      step as ⟨i1, hi1⟩
      subst ha
      have := hadd (Or.inl hbt) hlt
      refine known_positions_loop.spec _ stop oc c f count2 i1 hs (by omega) (by omega) ?_ ?_
      · rw [hcount2]
        exact this.1
      · rw [hcount2, hi1]
        exact this.2
    · have hbf : ¬ flag f i.val = true := by rwa [← hb]
      split
      · have h1 : oc.val ≤ i.val := by scalar_tac
        split
        · have h2 : i.val < c.val := by scalar_tac
          step as ⟨a, ha⟩
          step as ⟨count2, hcount2⟩
          step as ⟨i1, hi1⟩
          subst ha
          have := hadd (Or.inr ⟨h1, h2⟩) hlt
          refine known_positions_loop.spec _ stop oc c f count2 i1 hs (by omega) (by omega) ?_ ?_
          · rw [hcount2]
            exact this.1
          · rw [hcount2, hi1]
            exact this.2
        · have h2 : ¬ i.val < c.val := by scalar_tac
          simp only [Std.bind_ok]
          step as ⟨i1, hi1⟩
          refine known_positions_loop.spec known stop oc c f count i1 hs (by omega) (by omega)
            hnd ?_
          rw [hi1, known_succ_neg f _ _ _ (fun p => p.elim hbf (fun q => h2 q.2))]
          exact hfs
      · have h1 : ¬ oc.val ≤ i.val := by scalar_tac
        simp only [Std.bind_ok]
        step as ⟨i1, hi1⟩
        refine known_positions_loop.spec known stop oc c f count i1 hs (by omega) (by omega) hnd ?_
        rw [hi1, known_succ_neg f _ _ _ (fun p => p.elim hbf (fun q => h1 q.1))]
        exact hfs
  · have hge : stop.val ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    have e : i.val = stop.val := by omega
    rw [← e]
    exact ⟨hc, hnd, hfs⟩
termination_by stop.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The sum of the logarithms of `i ^^^ j` over the listed positions `j`. -/
def lsum (log : Table) (l : List Std.Usize) (i : Nat) : Nat :=
  (l.map (fun x => get log (i ^^^ x.val))).sum

theorem lsum_take_succ (log : Table) (l : List Std.Usize) (i k : Nat) (h : k < l.length) :
    lsum log (l.take (k + 1)) i = lsum log (l.take k) i + get log (i ^^^ l[k].val) := by
  unfold lsum
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem lsum_eq (log : Table) (l : List Std.Usize) (n i : Nat) (hnd : (klist l n).Nodup) :
    lsum log (l.take n) i = ∑ j ∈ (klist l n).toFinset, get log (i ^^^ j) := by
  rw [List.sum_toFinset _ hnd]
  unfold lsum klist
  rw [List.map_map]
  rfl

theorem lsum_le (log : Table) (l : List Std.Usize) (i : Nat) :
    lsum log l i ≤ l.length * 65535 := by
  unfold lsum
  induction l with
  | nil => simp
  | cons a l ih =>
    have := get_lt log (i ^^^ a.val)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul]
    omega

theorem direct_sums_inner.spec (known : Slice Std.Usize) (log : Table) (i : Std.Usize)
    (sum : Std.U32) (k : Std.Usize)
    (hlen : known.val.length ≤ 32) (hmem : ∀ x ∈ known.val, x.val < 65536)
    (hi : i.val < 65536) (hsum : sum.val = lsum log (known.val.take k.val) i.val) :
    rate.schedule.direct_sums_loop0_loop0 known log i sum k ⦃ r =>
      r.val = lsum log known.val i.val ⦄ := by
  unfold rate.schedule.direct_sums_loop0_loop0
  simp only []
  split
  · have hlt : k.val < known.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi2' : i2.val < 65536 := by
      rw [hi2]
      exact hmem _ (List.getElem_mem _)
    have hi3' : i3.val = i.val ^^^ i2.val := by rw [hi3, UScalar.val_xor]
    have hx := xor_lt i.val i2.val hi hi2'
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hb := lsum_le log (known.val.take k.val) i.val
    rw [List.length_take] at hb
    have hmin : min k.val known.val.length ≤ 32 := by omega
    have hb' : sum.val ≤ 32 * 65535 := by
      rw [hsum]
      exact Nat.le_trans hb (Nat.mul_le_mul_right _ hmin)
    have h5 : i5.val = i4.val := by
      rw [hi5]
      simp
    have h4 : i4.val < 65536 := by scalar_tac
    step as ⟨sum1, hsum1⟩
    step as ⟨k1, hk1⟩
    refine direct_sums_inner.spec known log i sum1 k1 hlen hmem hi ?_
    rw [hk1, lsum_take_succ log _ _ _ hlt, hsum1, hsum, h5, hi4, get_index log i3 (by simp; omega),
      hi3', hi2]
  · have hge : known.val.length ≤ k.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [hsum, List.take_of_length_le hge]
termination_by known.val.length - k.val
decreasing_by scalar_decr_tac

theorem direct_sums_loop.spec (L : Nat) (erasures : Slice Std.U16) (known : Slice Std.Usize)
    (log : Table) (i : Std.Usize) (hL : erasures.val.length = L) (hL' : L ≤ 65536)
    (hi : i.val ≤ L) (hlen : known.val.length ≤ 32) (hmem : ∀ x ∈ known.val, x.val < 65536)
    (hinv : ∀ x < i.val, sget erasures x = 65535 - lsum log known.val x % 65535) :
    rate.schedule.direct_sums_loop0 erasures known log i ⦃ r =>
      r.val.length = L ∧ ∀ x < L, sget r x = 65535 - lsum log known.val x % 65535 ⦄ := by
  unfold rate.schedule.direct_sums_loop0
  simp only [engine.field.GF_MODULUS]
  split
  · have hlt : i.val < L := by scalar_tac
    step with direct_sums_inner.spec known log i 0#u32 0#usize hlen hmem (by omega)
      (by simp [lsum]) as ⟨sum, hsum⟩
    step as ⟨i2, hi2⟩
    have h2 : i2.val = 65535 := by
      rw [hi2]
      simp
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have h3 : i3.val < 65535 := by
      rw [hi3, h2]
      exact Nat.mod_lt _ (by decide)
    have h4 : i4.val = i3.val := by
      rw [hi4, UScalar.cast_val_eq]
      change _ % 2 ^ 16 = _
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    step as ⟨i6, hi6⟩
    subst hs
    refine direct_sums_loop.spec L _ known log i6 (by simpa using hL) hL' (by omega) hlen hmem ?_
    intro x hx
    rw [sget_set _ _ _ _ (by omega)]
    by_cases e : x = i.val
    · rw [ifp e, hi5, h4, hi3, h2, hsum, e]
    · rw [ifn e]
      exact hinv x (by omega)
  · have hge : L ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hL, fun x hx => hinv x (by omega)⟩
termination_by L - i.val
decreasing_by scalar_decr_tac

/-- The sum over a set of known positions, reduced, is congruent to the sum of the logarithms
over the known positions other than `i`: the logarithm of zero is `GF_MODULUS`. -/
theorem direct_cast (exp log : Table) (h : TableSpec exp log) (K : Finset Nat) (i : Nat) :
    (((∑ j ∈ K, get log (i ^^^ j)) % 65535 : Nat) : Z)
      = ∑ j ∈ K.erase i, logZ log (i ^^^ j) := by
  rw [sum_logZ, cast_eq_iff, Nat.mod_mod]
  by_cases c : i ∈ K
  · rw [← add_sum_erase K _ c, Nat.xor_self, h.log_zero, Nat.add_mod_left]
  · rw [erase_eq_of_notMem c]

/-- `locator_direct` leaves at every position of a short domain the logarithm of the product
of `w i + w j` over the erased positions `j` other than `i`. -/
theorem locator_direct.spec (k : Nat) (erasures : Slice Std.U16) (oc : Std.Usize)
    (f : formal.environment.model.rate.Flags) (exp log : Table) (ht : TableSpec exp log) (hk : k ≤ 16)
    (hoc : oc.val ≤ 65536) (hlen : erasures.val.length ≤ 32)
    (hn : erasures.val.length ≤ 2 ^ k) :
    rate.schedule.locator_direct RInst erasures oc f log ⦃ r =>
      r.val.length = erasures.val.length ∧
      ∀ i < erasures.val.length, gx (sget r i)
        = locProd (erasedLow f oc.val (np2 oc.val) erasures.val.length (2 ^ k)) i ⦄ := by
  unfold rate.schedule.locator_direct
  step as ⟨c, hc⟩
  simp only [rate.schedule.known_positions, rate.schedule.direct_sums]
  step with known_positions_loop.spec _ (Slice.len erasures) oc c f 0#usize 0#usize
    (by simpa using hlen) (by simp) (by simp) (by simp [klist]) (by ext a; simp [klist, mem_known])
    as ⟨count, known1, hcount, hnd, hfs⟩
  step as ⟨s, hs1, hs2⟩
  have hs : s.val = known1.val.take count.val := by
    rw [hs1]
    simp [List.slice]
  have hK : ∀ j ∈ known f oc.val c.val erasures.val.length, j < 2 ^ k := by
    intro j hj
    rw [mem_known] at hj
    omega
  have hfs' : (klist known1.val count.val).toFinset
      = known f oc.val c.val erasures.val.length := hfs
  step with direct_sums_loop.spec erasures.val.length erasures s log 0#usize rfl (by omega)
    (by simp) (by rw [hs]; simp) (by
      intro x hx
      rw [hs] at hx
      have hm : x.val ∈ (klist known1.val count.val).toFinset :=
        List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
      rw [hfs', mem_known] at hm
      omega) (by simp) as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  intro i hi
  rw [hr2 i hi, hs, lsum_eq log _ _ _ hnd, hfs', ← hc]
  exact gx_neg_locator k hk exp log ht _ hK i (by omega) _
    (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (direct_cast exp log ht _ i)

end
end commonware_verification_reed_solomon.low_locator
