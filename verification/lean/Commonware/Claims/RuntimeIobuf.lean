import Commonware.Claims.Holds
import Commonware.LawProof.SliceLaw
import Commonware.Extracted.commonware_runtime.Funs

namespace Commonware.Claims.RuntimeIobuf

open Commonware LawProof
open commonware_runtime.iobuf.buf.formal.claims commonware_runtime.iobuf.buf.formal.claims.inputs

theorem usize_ext {a b : Usize} (h : a.val.toNat = b.val.toNat) : a = b := by
  cases a with | mk a => cases b with | mk b => exact congrArg Usize.mk (UInt64.toNat_inj.mp h)

/-- `==` on `usize`, as the generated code calls it. -/
theorem eq_usize (a b : Usize) :
    @core.cmp.PartialEq.eq Usize Usize instPartialEqUsize a b = pure (a == b) := rfl

/-- `==` on pairs of `usize`. -/
theorem eq_pair (a b c d : Usize) :
    @core.cmp.PartialEq.eq (Usize × Usize) (Usize × Usize) instPartialEqProd (a, b) (c, d) =
      (if a == c then pure (b == d) else pure false) := by
  show (do if ← core.cmp.PartialEq.eq a c then core.cmp.PartialEq.eq b d else pure false) = _
  rw [eq_usize]
  simp only [pure_bind]
  split <;> simp [eq_usize]

theorem full_holds (input : Len) : Holds (resolve_range_full input) := by
  intro w
  unfold resolve_range_full
  simp only [wp_bind]
  refine wp_resolve_range (s := .Unbounded) (e := .Unbounded) input.len
    core.ops.range.RangeFull.mk rfl rfl rfl ?_ ?_
  · intro i j hi hj hij hjl
    simp only [startOf, endOf, Option.some.injEq] at hi hj
    have hi' : i = 0 := usize_ext hi.symm
    have hj' : j = input.len := usize_ext hj.symm
    subst hi' hj'
    simp [Post.bind, eq_pair]
  · intro h
    exact absurd ⟨0, input.len.val.toNat, rfl, rfl, Nat.zero_le _, Nat.le_refl _⟩ h

theorem from_holds (input : Bounds) : Holds (resolve_range_from input) := by
  intro w
  unfold resolve_range_from
  simp only [usize_gt]
  by_cases h : input.len.val.toNat < input.start.val.toNat
  · simp [h, wp_pure]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, wp_bind]
    refine wp_resolve_range (s := .Included input.start) (e := .Unbounded) input.len
      (core.ops.range.RangeFrom.mk input.start) rfl rfl rfl ?_ ?_
    · intro i j hi hj hij hjl
      simp only [startOf, endOf, Option.some.injEq] at hi hj
      have hi' : i = input.start := usize_ext hi.symm
      have hj' : j = input.len := usize_ext hj.symm
      subst hi' hj'
      simp [Post.bind, eq_pair]
    · intro hn
      exact absurd ⟨input.start.val.toNat, input.len.val.toNat, rfl, rfl,
        Nat.le_of_not_lt h, Nat.le_refl _⟩ hn

theorem exact_holds (input : Bounds) : Holds (resolve_range_exact input) := by
  intro w
  unfold resolve_range_exact
  simp only [usize_le]
  by_cases h1 : input.start.val.toNat ≤ input.end.val.toNat
  · by_cases h2 : input.end.val.toNat ≤ input.len.val.toNat
    · simp only [h1, h2, decide_true, ↓reduceIte, wp_bind]
      refine wp_resolve_range (s := .Included input.start) (e := .Excluded input.end) input.len
        (core.ops.range.Range.mk input.start input.end) rfl rfl rfl ?_ ?_
      · intro i j hi hj hij hjl
        simp only [startOf, endOf, Option.some.injEq] at hi hj
        have hi' : i = input.start := usize_ext hi.symm
        have hj' : j = input.end := usize_ext hj.symm
        subst hi' hj'
        simp [Post.bind, eq_pair]
      · intro hn
        exact absurd ⟨input.start.val.toNat, input.end.val.toNat, rfl, rfl, h1, h2⟩ hn
    · simp [h1, h2, wp_pure]
  · simp [h1, wp_pure]

end Commonware.Claims.RuntimeIobuf

theorem commonware_runtime.iobuf.buf.formal.claims.resolve_range_exact.holds :
    ∀ input, Commonware.Claims.Holds (commonware_runtime.iobuf.buf.formal.claims.resolve_range_exact input) :=
  Commonware.Claims.RuntimeIobuf.exact_holds

theorem commonware_runtime.iobuf.buf.formal.claims.resolve_range_from.holds :
    ∀ input, Commonware.Claims.Holds (commonware_runtime.iobuf.buf.formal.claims.resolve_range_from input) :=
  Commonware.Claims.RuntimeIobuf.from_holds

theorem commonware_runtime.iobuf.buf.formal.claims.resolve_range_full.holds :
    ∀ input, Commonware.Claims.Holds (commonware_runtime.iobuf.buf.formal.claims.resolve_range_full input) :=
  Commonware.Claims.RuntimeIobuf.full_holds

#check_claims commonware_runtime.iobuf.buf.formal.claims
