module

public import CommonwareQmdb.WalkFloor

/-! # The walk decides what `Walk::reachable` counts

Proves `walk_keeps_floor` of `floor/formal/claims.rs`. `reachN` is what production's
`Walk::reachable` computes (`reachable_loop_spec`); `drive_loop_reach` shows that, on active
updates all below the walk's end, the driver's loop decides at most `reachN` of them and at least
as many as the policy lets it. The floor invariant comes from `drive_loop_spec` in
`WalkFloor.lean`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_verification_qmdb.formal.reach_proof
open commonware_verification_qmdb.formal

/-- What `Walk::reachable` counts, over naturals: the candidates from index `c` on that a walk
with floor `F`, skips `S` and `E - c` entries left reaches. -/
def reachN (l : List Std.U64) (E F S c : Nat) : Nat :=
  if h : c < l.length ∧ c < E then
    if S < (l[c]'h.1).val - F then c
    else reachN l E ((l[c]'h.1).val + 1) (S - ((l[c]'h.1).val - F)) (c + 1)
  else c
termination_by l.length - c

theorem reachN_ge (l : List Std.U64) (E F S c : Nat) : c ≤ reachN l E F S c := by
  unfold reachN
  split
  · split
    · omega
    · have := reachN_ge l E ((l[c]'(by omega)).val + 1) (S - ((l[c]'(by omega)).val - F)) (c + 1)
      omega
  · omega
termination_by l.length - c
decreasing_by omega

theorem reachN_step (l : List Std.U64) (E F S c : Nat) (h : c < l.length ∧ c < E) :
    reachN l E F S c = if S < (l[c]'h.1).val - F then c
      else reachN l E ((l[c]'h.1).val + 1) (S - ((l[c]'h.1).val - F)) (c + 1) := by
  rw [reachN]; simp [h]

theorem reachN_stop (l : List Std.U64) (E F S c : Nat) (h : ¬(c < l.length ∧ c < E)) :
    reachN l E F S c = c := by
  rw [reachN]; simp [h]

theorem reachable_loop_spec (E : Std.Usize) (active : Slice Std.U64) (F S : Std.U64)
    (count : Std.Usize) (hasc : Asc active.val 0) (hF : AtLeast active.val count.val F.val)
    (hmax : ∀ j (h : j < active.val.length), (active.val[j]'h).val < U64.max) :
    walk.Walk.reachable_loop E active F S count ⦃ n =>
      n.val = reachN active.val E.val F.val S.val count.val ⦄ := by
  unfold walk.Walk.reachable_loop
  step*
  · have hlt : count.val < active.val.length := by scalar_tac
    rw [loc_post]; exact hF _ hlt le_rfl
  · have hlt : count.val < active.val.length := by scalar_tac
    have hE : count.val < E.val := by scalar_tac
    rw [reachN_step _ _ _ _ _ ⟨hlt, hE⟩]
    have : S.val < (active.val[count.val]'hlt).val - F.val := by
      rw [← loc_post]; have := ‹gap > S›; scalar_tac
    simp [this]
  · intro j hj hij
    have hlt : count.val < active.val.length := by scalar_tac
    have := asc_lt hasc (j - count.val - 1) count.val (by omega)
    have e : count.val + (j - count.val - 1) + 1 = j := by omega
    simp only [e] at this
    rw [floor1_post, loc_post]; omega
  · have hlt : count.val < active.val.length := by scalar_tac
    have hE : count.val < E.val := by scalar_tac
    rw [reachN_step _ _ _ _ _ ⟨hlt, hE⟩]
    have : ¬ S.val < (active.val[count.val]'hlt).val - F.val := by
      rw [← loc_post]; have := ‹¬gap > S›; scalar_tac
    simp only [this, ite_false, n_post, floor1_post, skips1_post, gap_post, count1_post, loc_post]
  · rw [reachN_stop]; intro h; have := ‹¬count < E›; scalar_tac
  · rw [reachN_stop]; intro h; have := ‹¬count < active.len›; scalar_tac
termination_by active.val.length - count.val
decreasing_by all_goals scalar_decr_tac

theorem drive_loop_reach (active : Slice Std.U64) (stop E : Std.Usize) (hasc : Asc active.val 0)
    (w : walk.Walk) (decided : Std.Usize) (hE : w.entries.val + decided.val = E.val)
    (h2 : w.floor.val ≤ w.«end».val)
    (h5 : AtLeast active.val decided.val w.floor.val)
    (hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w.«end».val) :
    formal.environment.harness.drive_loop active stop w decided ⦃ r =>
      r.2.val ≤ reachN active.val E.val w.floor.val w.skips.val decided.val ∧
      min (reachN active.val E.val w.floor.val w.skips.val decided.val) stop.val ≤ r.2.val ⦄ := by
  rw [formal.environment.harness.drive_loop]
  by_cases hEn : w.entries > 0#usize
  · simp only [hEn, ↓reduceIte]
    by_cases hD : decided ≥ active.len
    · simp only [hD, ↓reduceIte]
      have hfe : w.floor ≤ w.«end» := (UScalar.le_equiv _ _).2 h2
      step with walk_exhaust_spec w hfe as ⟨walk2, p1, p2, p3, p4⟩
      have hs : reachN active.val E.val w.floor.val w.skips.val decided.val = decided.val :=
        reachN_stop _ _ _ _ _ (by intro h; have := h.1; simp only [Slice.len] at hD; scalar_tac)
      simp only [hs]; omega
    · simp only [hD, ↓reduceIte]
      have hlt : decided.val < active.val.length := by simp only [Slice.len] at hD; scalar_tac
      step as ⟨i1, i1_post⟩
      have hi1 : i1.val < w.«end».val := by rw [i1_post]; exact hall _ hlt
      have hni : ¬ i1 ≥ w.«end» := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
      simp only [hni, ↓reduceIte]
      have hfi : w.floor.val ≤ i1.val := by rw [i1_post]; exact h5 _ hlt le_rfl
      have hdE : decided.val < E.val := by have := (UScalar.lt_equiv _ _).1 hEn; simp at this; omega
      rw [reachN_step _ _ _ _ _ ⟨hlt, hdE⟩]
      unfold walk.Walk.reach
      step*
      simp only [← i1_post]
      by_cases hg : x > w.skips
      · have hg' : w.skips.val < i1.val - w.floor.val := by
          have := (UScalar.lt_equiv _ _).1 hg; omega
        simp only [hg, ↓reduceIte]
        step*
      · have hg' : ¬ w.skips.val < i1.val - w.floor.val := by
          intro h; exact hg ((UScalar.lt_equiv _ _).2 (by omega))
        simp only [hg, ↓reduceIte, hg']
        step as ⟨sk, sk_post, sk_post1⟩
        simp only [↓reduceIte]
        have hge := reachN_ge active.val E.val (i1.val + 1) (w.skips.val - (i1.val - w.floor.val))
          (decided.val + 1)
        by_cases hs : decided = stop
        · simp only [hs, ↓reduceIte, WP.spec_ok]
          subst hs
          omega
        · simp only [hs, ↓reduceIte]
          unfold walk.Walk.decide
          step as ⟨e1, e1_post⟩
          step as ⟨f1, f1_post⟩
          step as ⟨d1, d1_post⟩
          have hpos : 0 < w.entries.val := by have := (UScalar.lt_equiv _ _).1 hEn; simpa using this
          have ih := drive_loop_reach active stop E hasc
            { floor := f1, «end» := w.«end», entries := e1, skips := sk } d1
            (by show e1.val + d1.val = E.val; omega) (by show f1.val ≤ w.«end».val; omega)
            (by
              intro j hj hij
              have := asc_lt hasc (j - decided.val - 1) decided.val (by omega)
              have e : decided.val + (j - decided.val - 1) + 1 = j := by omega
              simp only [e] at this
              show f1.val ≤ _; rw [f1_post, i1_post]; omega)
            (by simpa using hall)
          simp only at ih
          rw [f1_post, sk_post, x_post, d1_post] at ih
          exact ih
  · simp only [hEn, ↓reduceIte, WP.spec_ok]
    have h0 : w.entries.val = 0 := by
      have : ¬ 0 < w.entries.val := fun h => hEn ((UScalar.lt_equiv _ _).2 (by simpa using h))
      omega
    have hs : reachN active.val E.val w.floor.val w.skips.val decided.val = decided.val :=
      reachN_stop _ _ _ _ _ (by intro h; have := h.2; omega)
    simp only [hs]; omega
termination_by active.val.length - decided.val
decreasing_by all_goals scalar_decr_tac

theorem ex_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ r => P r ⦄)
    (h2 : m ⦃ r => Q r ⦄) : m ⦃ r => P r ∧ Q r ⦄ := by
  cases m <;> simp_all

end commonware_verification_qmdb.formal.reach_proof

namespace commonware_verification_qmdb.formal
open reach_proof

theorem walk_keeps_floor_true (input : claims.inputs.WalkKeepsFloor) :
    claims.walk_keeps_floor input ⦃ r => r = true ⦄ := by
  obtain ⟨floor, tip, entries, skips, active, stop⟩ := input
  unfold claims.walk_keeps_floor
  dsimp only
  generalize alloc.vec.Vec.deref active = active
  by_cases hgt : floor > tip
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
  simp only [hgt, ↓reduceIte]
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  swap
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  simp only [hbt, ↓reduceIte]
  have hasc := hb.mp hbt
  have hft : floor ≤ tip := not_lt.mp hgt
  obtain ⟨w0, hw0, n1, n2, n3, n4, n5⟩ := ex_of_spec (walk_new_spec floor tip entries skips hft)
  step as ⟨b1, hb1⟩
  by_cases hb1t : b1 = true
  · have hal : AtLeast active.val 0 floor.val := by
      intro j hj _
      have := hb1t; rw [hb1] at this; simp at this
      simp [this] at hj
    simp only [hb1t, ↓reduceIte]
    unfold formal.environment.harness.drive
    simp only [hw0, bind_ok]
    have hfl : w0.floor.val ≤ w0.«end».val := by rw [n1]; exact (UScalar.le_equiv _ _).1 n2
    have hds := drive_loop_spec active stop floor tip hasc w0 0#usize (by rw [n1]) hfl
      ((UScalar.le_equiv _ _).1 n3) (by simp) (by simpa [n1] using hal)
    have hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w0.«end».val := by
      intro j hj; have := hb1t; rw [hb1] at this; simp at this; simp [this] at hj
    obtain ⟨n, hn_eq, hn_val⟩ := ex_of_spec (reachable_loop_spec w0.entries active w0.floor
      w0.skips 0#usize hasc (by simpa [n1] using hal)
      (fun j h => by have := hall j h; have := u64_le_max w0.«end»; omega))
    have hdr := drive_loop_reach active stop w0.entries hasc w0 0#usize (by simp) hfl
      (by simpa [n1] using hal) hall
    step with spec_and hds hdr as ⟨walk2, decided, r1, r2, r3, r4, r5, r6, q1, q2⟩
    have hnv : n.val = reachN active.val w0.entries.val w0.floor.val w0.skips.val 0 := by
      simpa using hn_val
    rw [← hnv] at q1 q2
    have c1 : floor ≤ walk2.floor := (UScalar.le_equiv _ _).2 r1
    have c2 : walk2.floor ≤ walk2.«end» := (UScalar.le_equiv _ _).2 r2
    have c3 : walk2.«end» ≤ tip := (UScalar.le_equiv _ _).2 r3
    have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
    have hrn : walk.Walk.reachable w0 active = ok n := hn_eq
    have hdn : decided ≤ n := (UScalar.le_equiv _ _).2 q1
    have hm : core.cmp.impls.OrdUsize.min n stop ≤ decided :=
      (UScalar.le_equiv _ _).2 (by rw [core.cmp.impls.OrdUsize.min_val]; omega)
    simp only [c1, c2, c3, c4, ite_true, hrn, bind_ok, hdn, Std.lift, hm]
    split
    · simp
    · have hlt : decided.val < active.val.length := by
        have : ¬ decided = active.len := ‹_›
        have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
        simp only [Slice.len] at this; scalar_tac
      step as ⟨x, hx⟩
      have hge := r5 decided.val hlt le_rfl
      rw [← hx] at hge
      have : x ≥ walk2.floor := (UScalar.le_equiv _ _).2 hge
      simp [this]
  · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < active.val.length := by
      have := hb1t; rw [hb1] at this; simp at this; exact List.length_pos_iff.mpr this
    step as ⟨i1, hi1⟩
    by_cases hlt0 : i1 < floor
    · simp only [hlt0, ↓reduceIte, WP.spec_ok]
    simp only [hlt0, ↓reduceIte]
    have hal : AtLeast active.val 0 floor.val := by
      refine atLeast_of_first hasc hne ?_
      have : ¬ i1.val < floor.val := fun h => hlt0 ((UScalar.lt_equiv _ _).2 h)
      rw [hi1] at this; omega
    unfold formal.environment.harness.drive
    simp only [hw0, bind_ok]
    have hfl : w0.floor.val ≤ w0.«end».val := by rw [n1]; exact (UScalar.le_equiv _ _).1 n2
    have hds := drive_loop_spec active stop floor tip hasc w0 0#usize (by rw [n1]) hfl
      ((UScalar.le_equiv _ _).1 n3) (by simp) (by simpa [n1] using hal)
    have hlast : active.len.val - 1 < active.val.length := by simp only [Slice.len]; scalar_tac
    by_cases hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w0.«end».val
    · obtain ⟨n, hn_eq, hn_val⟩ := ex_of_spec (reachable_loop_spec w0.entries active w0.floor
        w0.skips 0#usize hasc (by simpa [n1] using hal)
        (fun j h => by have := hall j h; have := u64_le_max w0.«end»; omega))
      have hdr := drive_loop_reach active stop w0.entries hasc w0 0#usize (by simp) hfl
        (by simpa [n1] using hal) hall
      step with spec_and hds hdr as ⟨walk2, decided, r1, r2, r3, r4, r5, r6, q1, q2⟩
      have hnv : n.val = reachN active.val w0.entries.val w0.floor.val w0.skips.val 0 := by
        simpa using hn_val
      rw [← hnv] at q1 q2
      have c1 : floor ≤ walk2.floor := (UScalar.le_equiv _ _).2 r1
      have c2 : walk2.floor ≤ walk2.«end» := (UScalar.le_equiv _ _).2 r2
      have c3 : walk2.«end» ≤ tip := (UScalar.le_equiv _ _).2 r3
      have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
      have hrn : walk.Walk.reachable w0 active = ok n := hn_eq
      have hdn : decided ≤ n := (UScalar.le_equiv _ _).2 q1
      have hm : core.cmp.impls.OrdUsize.min n stop ≤ decided :=
        (UScalar.le_equiv _ _).2 (by rw [core.cmp.impls.OrdUsize.min_val]; omega)
      simp only [c1, c2, c3, c4, ite_true, hrn, bind_ok, hdn, Std.lift, hm]
      split
      · step*
      · have hlt : decided.val < active.val.length := by
          have : ¬ decided = active.len := ‹_›
          have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
          simp only [Slice.len] at this; scalar_tac
        step as ⟨x, hx⟩
        have hge := r5 decided.val hlt le_rfl
        rw [← hx] at hge
        have : x ≥ walk2.floor := (UScalar.le_equiv _ _).2 hge
        simp only [this, ↓reduceIte]
        step*
    · step with hds as ⟨walk2, decided, r1, r2, r3, r4, r5, r6⟩
      have c1 : floor ≤ walk2.floor := (UScalar.le_equiv _ _).2 r1
      have c2 : walk2.floor ≤ walk2.«end» := (UScalar.le_equiv _ _).2 r2
      have c3 : walk2.«end» ≤ tip := (UScalar.le_equiv _ _).2 r3
      have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
      simp only [c1, c2, c3, c4, ite_true]
      obtain ⟨j, hj, hje⟩ : ∃ j, ∃ h : j < active.val.length,
          w0.«end».val ≤ (active.val[j]'h).val := by
        by_contra hc; apply hall; intro j h; by_contra h'; exact hc ⟨j, h, by omega⟩
      have hle : (active.val[j]'hj).val ≤
          (active.val[active.val.length - 1]'(by omega)).val := by
        rcases Nat.lt_or_ge j (active.val.length - 1) with h | h
        · have := asc_lt hasc (active.val.length - 1 - j - 1) j (by omega)
          have e : j + (active.val.length - 1 - j - 1) + 1 = active.val.length - 1 := by omega
          simp only [e] at this; omega
        · have e : j = active.val.length - 1 := by omega
          simp only [e]; exact le_rfl
      have hlastE : walk2.«end».val ≤
          (active.val[active.val.length - 1]'(by omega)).val := by omega
      split
      · step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have e : i4.val = active.val.length - 1 := by simp only [Slice.len] at hi4; scalar_tac
        have : i5 ≥ walk2.«end» :=
          (UScalar.le_equiv _ _).2 (by rw [hi5]; simp only [e]; exact hlastE)
        simp [this]
      · have hlt : decided.val < active.val.length := by
          have : ¬ decided = active.len := ‹_›
          have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
          simp only [Slice.len] at this; scalar_tac
        step as ⟨x, hx⟩
        have hge := r5 decided.val hlt le_rfl
        rw [← hx] at hge
        have : x ≥ walk2.floor := (UScalar.le_equiv _ _).2 hge
        simp only [this, ↓reduceIte]
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have e : i4.val = active.val.length - 1 := by simp only [Slice.len] at hi4; scalar_tac
        have : i5 ≥ walk2.«end» :=
          (UScalar.le_equiv _ _).2 (by rw [hi5]; simp only [e]; exact hlastE)
        simp [this]

end commonware_verification_qmdb.formal
