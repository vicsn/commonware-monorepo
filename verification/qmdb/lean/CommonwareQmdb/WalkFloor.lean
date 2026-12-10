module

public import CommonwareQmdb.Walk

/-! # The floor invariant

Proves `walk_keeps_floor` of `floor/formal/claims.rs`: the driver `drive` of `floor/formal/environment/harness.rs`
keeps the floor in `floor..=tip`, at most at the walk's end and at or below every active update it did
not decide. The proof is an induction over the driver's loop, using the specifications of the walk's
methods in `Walk.lean`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_verification_qmdb.formal

/-- The values from index `i` on are strictly ascending. -/
def Asc (l : List Std.U64) (i : Nat) : Prop :=
  ∀ j (h : j + 1 < l.length), i ≤ j → (l[j]'(by omega)).val < (l[j + 1]'h).val

/-- Every value from index `i` on is at least `b`. -/
def AtLeast (l : List Std.U64) (i : Nat) (b : Nat) : Prop :=
  ∀ j (h : j < l.length), i ≤ j → b ≤ (l[j]'h).val

@[step]
theorem ascends_spec (values : Slice Std.U64) (i : Std.Usize) :
    claims.terms.ascends values i ⦃ r => (r = true ↔ Asc values.val i.val) ⦄ := by
  unfold claims.terms.ascends
  step*
  · have hl : values.val.length ≤ i.val := by simp only [Slice.len] at *; scalar_tac
    exact ⟨fun _ j h hij => by omega, fun _ => trivial⟩
  · have hl : values.val.length = i.val + 1 := by
      have : i3.val = 1 := by simp [‹i3 = 1#usize›]
      simp only [Slice.len] at *; scalar_tac
    exact ⟨fun _ j h hij => by omega, fun _ => trivial⟩
  · have hne : i3.val ≠ 1 := by
      intro h; apply ‹¬i3 = 1#usize›; exact UScalar.eq_of_val_eq (by simpa using h)
    have hlt : i.val + 1 < values.val.length := by simp only [Slice.len] at *; scalar_tac
    have e1 : values.val[i.val]'(by omega) = i4 := i4_post.symm
    have e2 : values.val[i.val + 1]'hlt = i6 := by
      rw [i6_post]; congr 1; exact i5_post.symm
    have ge : i6.val ≤ i4.val := (UScalar.le_equiv _ _).1 ‹_›
    constructor
    · intro h; cases h
    · intro H
      have := H i.val hlt le_rfl
      rw [e1, e2] at this
      omega
  · have hne : i3.val ≠ 1 := by
      intro h; apply ‹¬i3 = 1#usize›; exact UScalar.eq_of_val_eq (by simpa using h)
    have hlt : i.val + 1 < values.val.length := by simp only [Slice.len] at *; scalar_tac
    have e1 : values.val[i.val]'(by omega) = i4 := i4_post.symm
    have e2 : values.val[i.val + 1]'hlt = i6 := by
      rw [i6_post]; congr 1; exact i5_post.symm
    have lt : i4.val < i6.val := by
      have := ‹¬i4 ≥ i6›
      have h2 : ¬ i6.val ≤ i4.val := fun h => this ((UScalar.le_equiv _ _).2 h)
      omega
    rw [r_post]
    constructor
    · intro H j h hij
      by_cases hji : j = i.val
      · subst hji
        rw [e1]
        have : values.val[i.val + 1]'h = i6 := e2
        rw [this]; exact lt
      · exact H j h (by omega)
    · intro H j h hij
      exact H j h (by omega)
termination_by values.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem asc_lt {l : List Std.U64} (hasc : Asc l 0) :
    ∀ n j (h : j + n + 1 < l.length), (l[j]'(by omega)).val < (l[j + n + 1]'h).val := by
  intro n
  induction n with
  | zero => intro j h; exact hasc j h (Nat.zero_le _)
  | succ n ih =>
    intro j h
    have h1 := ih j (by omega)
    have h2 := hasc (j + n + 1) (by omega) (Nat.zero_le _)
    have : j + (n + 1) + 1 = j + n + 1 + 1 := by omega
    simp only [this]
    omega

theorem atLeast_of_first {l : List Std.U64} (hasc : Asc l 0) {d b : Nat} (hd : d < l.length)
    (hb : b ≤ (l[d]'hd).val) : AtLeast l d b := by
  intro j hj hij
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact hb
  · have := asc_lt hasc (j - d - 1) d (by omega)
    have e : d + (j - d - 1) + 1 = j := by omega
    simp only [e] at this
    omega

theorem u64_le_max (x : Std.U64) : x.val ≤ U64.max := by scalar_tac

theorem drive_loop_spec (active : Slice Std.U64) (stop : Std.Usize) (f0 tip : Std.U64)
    (hasc : Asc active.val 0) (w : walk.Walk) (decided : Std.Usize)
    (h1 : f0.val ≤ w.floor.val) (h2 : w.floor.val ≤ w.«end».val) (h3 : w.«end».val ≤ tip.val)
    (h4 : decided.val ≤ active.val.length) (h5 : AtLeast active.val decided.val w.floor.val) :
    formal.environment.harness.drive_loop active stop w decided ⦃ r =>
      f0.val ≤ r.1.floor.val ∧ r.1.floor.val ≤ r.1.«end».val ∧ r.1.«end».val ≤ tip.val ∧
      r.2.val ≤ active.val.length ∧ AtLeast active.val r.2.val r.1.floor.val ⦄ := by
  rw [formal.environment.harness.drive_loop]
  · by_cases hE : w.entries > 0#usize
    · simp only [hE, ↓reduceIte]
      by_cases hD : decided ≥ active.len
      · simp only [hD, ↓reduceIte]
        -- no active update remains: exhaust
        step as ⟨walk2, p1, p2, p3, p4⟩
        have hl : active.val.length ≤ decided.val := by
          have := ‹decided ≥ active.len›; simp only [Slice.len] at this; scalar_tac
        have p1' : walk2.«end».val = w.«end».val := by rw [p1]
        have p3' := (UScalar.le_equiv _ _).1 p3
        have p4' := (UScalar.le_equiv _ _).1 p4
        exact ⟨by omega, by omega, by omega, h4, fun j hj hij => by omega⟩
      · simp only [hD, ↓reduceIte]
        step as ⟨i1, i1_post⟩
        have hlt : decided.val < active.val.length := by
          have := ‹¬decided ≥ active.len›; simp only [Slice.len] at this; scalar_tac
        have e1 : active.val[decided.val]'hlt = i1 := i1_post.symm
        have hge : w.floor.val ≤ i1.val := by
          have := h5 decided.val hlt le_rfl
          rw [e1] at this; exact this
        split
        · have hend : w.«end».val ≤ i1.val := (UScalar.le_equiv _ _).1 ‹_›
          step as ⟨walk2, p1, p2, p3, p4⟩
          have p1' : walk2.«end».val = w.«end».val := by rw [p1]
          have p3' := (UScalar.le_equiv _ _).1 p3
          have p4' := (UScalar.le_equiv _ _).1 p4
          exact ⟨by omega, by omega, by omega, h4,
            atLeast_of_first hasc hlt (by rw [e1]; omega)⟩
        · have hin : i1.val < w.«end».val := by
            have : ¬ w.«end».val ≤ i1.val := fun h => ‹¬i1 ≥ w.«end»› ((UScalar.le_equiv _ _).2 h)
            omega
          have hle : w.floor ≤ i1 := (UScalar.le_equiv _ _).2 hge
          step with walk_reach_spec w i1 hle as ⟨b, walk2, q1, q2, q3, q4⟩
          have q1' : walk2.«end».val = w.«end».val := by rw [q1]
          cases b
          · have q4 := q4 rfl
            simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            have : walk2.floor.val < i1.val := (UScalar.lt_equiv _ _).1 q4.2
            have : w.floor.val ≤ walk2.floor.val := (UScalar.le_equiv _ _).1 q4.1
            exact ⟨by omega, by omega, by omega, h4,
              atLeast_of_first hasc hlt (by rw [e1]; omega)⟩
          · have q3 := q3 rfl
            have hf2 : walk2.floor.val = i1.val := by rw [q3]
            simp only [ite_true]
            split
            · simp only [WP.spec_ok]
              exact ⟨by omega, by omega, by omega, h4,
                atLeast_of_first hasc hlt (by rw [e1]; omega)⟩
            · have hent : 0 < walk2.entries.val := by
                rw [q2]; exact (UScalar.lt_equiv _ _).1 ‹w.entries > 0#usize›
              have hfl : walk2.floor.val < U64.max := by
                have := u64_le_max w.«end»
                omega
              step with walk_decide_spec walk2 hent hfl as ⟨walk3, d1, d2, d3⟩
              step as ⟨decided1, d4⟩
              have d2' : walk3.«end».val = w.«end».val := by rw [d2, q1]
              step with drive_loop_spec active stop f0 tip hasc walk3 decided1
                (by omega) (by omega) (by omega) (by omega)
                (by
                  intro j hj hij
                  have := asc_lt hasc (j - decided.val - 1) decided.val (by omega)
                  have e : decided.val + (j - decided.val - 1) + 1 = j := by omega
                  simp only [e] at this
                  rw [e1] at this
                  omega)
              exact ⟨r_post, r_post1, r_post2, r_post3, r_post4⟩
    · simp only [hE, ↓reduceIte, WP.spec_ok]; exact ⟨h1, h2, h3, h4, h5⟩

theorem walk_keeps_floor_true (input : claims.inputs.WalkKeepsFloor) :
    claims.walk_keeps_floor input ⦃ r => r = true ⦄ := by
  obtain ⟨floor, tip, entries, skips, active, stop⟩ := input
  unfold claims.walk_keeps_floor
  dsimp only
  generalize alloc.vec.Vec.deref active = active
  split
  · simp
  · step as ⟨b, hb⟩
    split
    · have hasc := hb.mp ‹_›
      step as ⟨b1, hb1⟩
      split
      · have hal : AtLeast active.val 0 floor.val := by
          intro j hj _
          have := ‹b1 = true›; rw [hb1] at this; simp at this
          simp [this] at hj
        unfold formal.environment.harness.drive
        step with walk_new_spec floor tip entries skips (not_lt.mp ‹¬floor > tip›) as
          ⟨walk1, n1, n2, n3, n4, n5⟩
        have hf1 : walk1.floor.val = floor.val := by rw [n1]
        have hn2 := (UScalar.le_equiv _ _).1 n2
        have hn3 := (UScalar.le_equiv _ _).1 n3
        step with drive_loop_spec active stop floor tip hasc walk1 0#usize
          (by omega) (by omega) (by omega) (by simp) (by simpa [hf1] using hal) as
          ⟨walk2, decided, r1, r2, r3, r4, r5⟩
        have c1 : floor ≤ walk2.floor := (UScalar.le_equiv _ _).2 r1
        have c2 : walk2.floor ≤ walk2.«end» := (UScalar.le_equiv _ _).2 r2
        have c3 : walk2.«end» ≤ tip := (UScalar.le_equiv _ _).2 r3
        have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
        simp only [c1, c2, c3, c4, ite_true]
        split
        · simp
        · have hlt : decided.val < active.val.length := by
            have : ¬ decided = active.len := ‹_›
            have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
            simp only [Slice.len] at this; scalar_tac
          step as ⟨x, hx⟩
          have hge := r5 decided.val hlt le_rfl
          rw [← hx] at hge
          simpa using (UScalar.le_equiv _ _).2 hge
      · step as ⟨i1, hi1⟩
        split
        · simp
        · have hal : AtLeast active.val 0 floor.val := by
            have hl : 0 < active.val.length := by
              have := ‹¬b1 = true›; rw [hb1] at this; simp at this
              exact List.length_pos_iff.mpr this
            refine atLeast_of_first hasc hl ?_
            have : ¬ i1.val < floor.val := fun h => ‹¬i1 < floor› ((UScalar.lt_equiv _ _).2 h)
            rw [hi1] at this; omega
          unfold formal.environment.harness.drive
          step with walk_new_spec floor tip entries skips (not_lt.mp ‹¬floor > tip›) as
            ⟨walk1, n1, n2, n3, n4, n5⟩
          have hf1 : walk1.floor.val = floor.val := by rw [n1]
          have hn2 := (UScalar.le_equiv _ _).1 n2
          have hn3 := (UScalar.le_equiv _ _).1 n3
          step with drive_loop_spec active stop floor tip hasc walk1 0#usize
            (by omega) (by omega) (by omega) (by simp) (by simpa [hf1] using hal) as
            ⟨walk2, decided, r1, r2, r3, r4, r5⟩
          have c1 : floor ≤ walk2.floor := (UScalar.le_equiv _ _).2 r1
          have c2 : walk2.floor ≤ walk2.«end» := (UScalar.le_equiv _ _).2 r2
          have c3 : walk2.«end» ≤ tip := (UScalar.le_equiv _ _).2 r3
          have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
          simp only [c1, c2, c3, c4, ite_true]
          split
          · simp
          · have hlt : decided.val < active.val.length := by
              have : ¬ decided = active.len := ‹_›
              have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
              simp only [Slice.len] at this; scalar_tac
            step as ⟨x, hx⟩
            have hge := r5 decided.val hlt le_rfl
            rw [← hx] at hge
            simpa using (UScalar.le_equiv _ _).2 hge
    · simp [WP.spec_ok]

end commonware_verification_qmdb.formal
