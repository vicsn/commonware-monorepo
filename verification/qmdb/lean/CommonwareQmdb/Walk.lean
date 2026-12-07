module

public import CommonwareQmdb.Gen.Funs
import all Aeneas.Std.Scalar.SaturatingOps

/-! # The floor walk's methods

What each method of production's floor walk (`floor/walk.rs`) guarantees from any walk state,
which `WalkFloor.lean` composes into the claim of `floor/formal/claims.rs`. Checked; nothing here
is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_storage.qmdb.floor.formal

theorem sat_add_val (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min U64.max (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add]
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  rw [← UScalar.max_UScalarTy_U64_eq]
  apply Nat.mod_eq_of_lt
  have : UScalar.max UScalarTy.U64 < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalar.max_UScalarTy_U64_eq]; scalar_tac
  omega

@[step]
theorem walk_new_spec (floor tip : Std.U64) (entries : Std.Usize) (skips : Std.U64) (h : floor ≤ tip) :
    walk.Walk.new floor tip entries skips ⦃ w => w.floor = floor ∧ floor ≤ w.«end» ∧ w.«end» ≤ tip ∧
      w.entries = entries ∧ w.skips = skips ⦄ := by
  unfold walk.Walk.new
  simp only [Std.lift]
  step*
  have h1 := sat_add_val floor skips
  have h2 := sat_add_val (core.num.U64.saturating_add floor skips) (UScalar.cast UScalarTy.U64 entries)
  scalar_tac

@[step]
theorem walk_reach_spec (w : walk.Walk) (loc : Std.U64) (h : w.floor ≤ loc) :
    walk.Walk.reach w loc ⦃ r => r.2.«end» = w.«end» ∧ r.2.entries = w.entries ∧
      (r.1 = true → r.2.floor = loc) ∧
      (r.1 = false → w.floor ≤ r.2.floor ∧ r.2.floor < loc) ⦄ := by
  unfold walk.Walk.reach
  step*
  all_goals simp
  all_goals scalar_tac

@[step]
theorem walk_exhaust_spec (w : walk.Walk) (h : w.floor ≤ w.«end») :
    walk.Walk.exhaust w ⦃ r => r.«end» = w.«end» ∧ r.entries = w.entries ∧ w.floor ≤ r.floor ∧
      r.floor ≤ w.«end» ⦄ := by
  unfold walk.Walk.exhaust
  simp only [Std.lift]
  step*
  simp
  scalar_tac

@[step]
theorem walk_decide_spec (w : walk.Walk) (h : 0 < w.entries.val) (h2 : w.floor.val < U64.max) :
    walk.Walk.decide w ⦃ r => r.floor.val = w.floor.val + 1 ∧ r.«end» = w.«end» ∧
      r.entries.val = w.entries.val - 1 ⦄ := by
  unfold walk.Walk.decide
  step*

end commonware_storage.qmdb.floor.formal
