module

public import CommonwareMerkle.Gen.Funs

/-! # The assumptions of `verification/merkle/src/lib.rs` as Lean structures

The Rust predicate `lawful` is the assumption. `Lawful` restates it in the form the proofs use,
and `lawful_holds` derives it from the extracted Rust predicate. Nothing here is trusted beyond the Rust predicates.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.element_spec

variable {N D : Type _}

open Classical in
/-- `lawful`: the geometry and the hash return, and `==` on digests decides equality. -/
structure Lawful (H : element.Nodes N D) (E : core.cmp.PartialEq D D) (nodes : N) : Prop where
  /-- `children` returns. -/
  children_ok : ∀ p h, ∃ c, H.children nodes p h = ok c
  /-- `leaf_digest` returns. -/
  leaf_ok : ∀ p e, ∃ d, H.leaf_digest nodes p e = ok d
  /-- `node_digest` returns. -/
  node_ok : ∀ p a b, ∃ d, H.node_digest nodes p a b = ok d
  /-- `==` decides equality. -/
  eq_ok : ∀ a b : D, E.eq a b = ok (decide (a = b))
  /-- `layout` returns. -/
  layout_ok : ∀ n i l, ∃ o, H.layout nodes n i l = ok o
  /-- `fold` returns. -/
  fold_ok : ∀ a b, ∃ d, H.fold nodes a b = ok d
  /-- `commit` returns. -/
  commit_ok : ∀ n i f, ∃ d, H.commit nodes n i f = ok d
  /-- `backward` returns. -/
  backward_ok : ∃ o, H.backward nodes = ok o

/-- A Rust `exists` over `m`'s result holds exactly when `m` returns. -/
theorem holds_bind_eq {α : Type _} (m : Result α) (d : α) :
    ((do let x ← m; ok (x = d)) ⦃ p => p ⦄) ↔ m = ok d := by
  cases m <;> simp

/-- A Rust `eq(from_bool(m), q)` holds exactly when `m` returns the truth of `q`. -/
theorem holds_decides (m : Result Bool) (q : Prop) [Decidable q] :
    ((do let b ← m; ok (b = true ↔ q)) ⦃ p => p ⦄) ↔ m = ok (decide q) := by
  cases m with
  | ret b => cases b <;> by_cases hq : q <;> simp [hq]
  | _ => simp

/-- The Rust predicate `lawful` gives `Lawful`. -/
theorem lawful_holds (H : element.Nodes N D) (E : core.cmp.PartialEq D D) (nodes : N)
    (law : (lawful H E nodes).holds) : Lawful H E nodes := by
  classical
  simp only [lawful, hax_lib.prop.constructors.forall, hax_lib.prop.constructors.and,
    bind_ok, Result.holds_ok, HaxProp.truth, id_eq, Prod.forall] at law
  simp only [lawful.closure.Insts.CoreOpsFunctionFnTuplePairU64U32Prop.call,
    lawful.closure.closure.Insts.CoreOpsFunctionFnTuplePairU64U64Prop,
    lawful.closure.closure.Insts.CoreOpsFunctionFnTuplePairU64U64Prop.call,
    lawful.closure_1.Insts.CoreOpsFunctionFnTuplePairU64Shared0SliceU8Prop.call,
    lawful.closure_1.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp,
    lawful.closure_1.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp.call,
    lawful.closure_2.Insts.CoreOpsFunctionFnTupleTupleU64Clause0_DigestClause0_DigestProp.call,
    lawful.closure_2.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp,
    lawful.closure_2.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp.call,
    lawful.closure_3.Insts.CoreOpsFunctionFnTuplePairProp.call,
    lawful.closure_4.Insts.CoreOpsFunctionFnTupleTupleU64UsizeU64Prop.call,
    lawful.closure_4.closure.Insts.CoreOpsFunctionFnTupleOptionLayoutProp,
    lawful.closure_4.closure.Insts.CoreOpsFunctionFnTupleOptionLayoutProp.call,
    lawful.closure_5.Insts.CoreOpsFunctionFnTuplePairProp.call,
    lawful.closure_5.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp,
    lawful.closure_5.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp.call,
    lawful.closure_6.Insts.CoreOpsFunctionFnTupleTupleU64UsizeClause0_DigestProp.call,
    lawful.closure_6.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp,
    lawful.closure_6.closure.Insts.CoreOpsFunctionFnTupleClause0_DigestProp.call,
    lawful.closure_7.Insts.CoreOpsFunctionFnTupleBoolProp,
    lawful.closure_7.Insts.CoreOpsFunctionFnTupleBoolProp.call,
    hax_lib.prop.constructors.exists, hax_lib.prop.constructors.eq,
    hax_lib.prop.constructors.from_bool, bind_ok, Result.holds_ok, HaxProp.truth,
    id_eq, Result.holds] at law
  simp [holds_bind_eq] at law
  obtain ⟨children, leaf, node, equal, layout, fold, commit, backward⟩ := law
  refine ⟨fun p h => ?_, leaf, node, fun a b => ?_, layout, fold, commit, ?_⟩
  · obtain ⟨l, r, hc⟩ := children p h
    exact ⟨(l, r), hc⟩
  · exact (holds_decides _ _).mp (equal a b)
  · rcases backward with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

end commonware_verification_merkle.element_spec
