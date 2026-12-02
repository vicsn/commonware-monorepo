module

public import CommonwareMerkle.Assumptions
import CommonwareMerkle.Claims

/-! # What is proved

For every `Nodes` implementation that is `Lawful` (`CommonwareMerkle/Assumptions.lean`), every
digest type and every input, the three claims of `storage/src/merkle/spec/claims.rs`, extracted by
Aeneas, return `true`. `#print axioms` checks that only Lean's standard axioms are used. An
auditor reads the Rust, `Lawful` and these statements; the proofs they import are checked by
Lean.
-/

public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.spec

open claims

private theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = ok true := by
  cases m <;> simp_all

/-- **Completeness.** The honest opening of every leaf of every peak is accepted and yields the
peak's digest. -/
theorem completeness_holds {N D : Type _} (H : element.Nodes N D) (A : core.convert.AsRef D (Slice Std.U8))
    (nodes : N) (law : Lawful H A nodes) (position : Std.U64) (height : Std.U32)
    (start : Std.U64) (elements : Slice (alloc.vec.Vec Std.U8)) (index : Std.U64) :
    completeness H A nodes position height start elements index = ok true :=
  ok_true (completeness_true law position height start elements index)

/-- **Binding.** Two accepted openings of different elements at one location of a peak, with the
same digest, give a collision that `is_collision` accepts. -/
theorem binding_holds {N D : Type _} (H : element.Nodes N D) (A : core.convert.AsRef D (Slice Std.U8))
    (nodes : N) (law : Lawful H A nodes) (position : Std.U64) (height : Std.U32)
    (start location : Std.U64) (a : Slice Std.U8) (pa : Slice D) (b : Slice Std.U8)
    (pb : Slice D) :
    binding H A nodes position height start location a pa b pb = ok true :=
  ok_true (binding_true law position height start location a pa b pb)

/-- **Root binding.** Two single-element proofs of different elements at one location that
`root_digest` accepts with the same root, whatever leaf counts and inactive peaks they claim,
give a collision that `is_collision` accepts. -/
theorem root_binding_holds {N D : Type _} (H : element.Nodes N D) (A : core.convert.AsRef D (Slice Std.U8))
    (nodes : N) (law : Lawful H A nodes) (location : Std.U64) (a : Slice Std.U8)
    (na : Std.U64) (ia : Std.Usize) (da : Slice D) (b : Slice Std.U8) (nb : Std.U64)
    (ib : Std.Usize) (db : Slice D) :
    root_binding H A nodes location a na ia da b nb ib db = ok true :=
  ok_true (root_binding_true law location a na ia da b nb ib db)

/-- info: 'commonware_verification_merkle.spec.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeness_holds

/-- info: 'commonware_verification_merkle.spec.binding_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binding_holds

/-- info: 'commonware_verification_merkle.spec.root_binding_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_binding_holds

end commonware_verification_merkle.spec
