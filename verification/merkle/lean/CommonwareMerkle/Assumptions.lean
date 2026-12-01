module

public import CommonwareMerkle.Gen.Funs

/-! # The assumptions of `verification/merkle/src/lib.rs` as Lean structures

The Rust predicates `lawful` and `ideal` are the assumptions. `Lawful` and `Ideal` restate them
in the form the proofs use, and `lawful_holds` and `ideal_holds` derive them from the extracted
Rust predicates. Nothing here is trusted beyond the Rust predicates.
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

/-- `ideal`: at a position, a digest determines a leaf's element and a node's children. -/
structure Ideal (H : element.Nodes N D) (nodes : N) : Prop where
  /-- Leaf digests are injective at each position. -/
  leaf_inj : ∀ p a b x, H.leaf_digest nodes p a = ok x → H.leaf_digest nodes p b = ok x → a = b
  /-- Node digests are injective at each position. -/
  node_inj : ∀ p a b c d x, H.node_digest nodes p a b = ok x → H.node_digest nodes p c d = ok x →
    a = c ∧ b = d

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
    hax_lib.prop.constructors.exists, hax_lib.prop.constructors.eq,
    hax_lib.prop.constructors.from_bool, bind_ok, Result.holds_ok, HaxProp.truth,
    id_eq, Result.holds] at law
  simp [holds_bind_eq] at law
  obtain ⟨children, leaf, node, equal⟩ := law
  refine ⟨fun p h => ?_, leaf, node, fun a b => ?_⟩
  · obtain ⟨l, r, hc⟩ := children p h
    exact ⟨(l, r), hc⟩
  · exact (holds_decides _ _).mp (equal a b)

/-- The Rust predicate `ideal` gives `Ideal`. -/
theorem ideal_holds (H : element.Nodes N D) (nodes : N)
    (ideal_law : (ideal H nodes).holds) : Ideal H nodes := by
  simp only [ideal, hax_lib.prop.constructors.forall, hax_lib.prop.constructors.and,
    bind_ok, Result.holds_ok, HaxProp.truth, id_eq, Prod.forall] at ideal_law
  simp only [ideal.closure.Insts.CoreOpsFunctionFnTupleTupleU64Shared0SliceU8Shared1SliceU8Prop.call,
    ideal.closure_1.Insts.CoreOpsFunctionFnTupleTupleU64Clause0_DigestClause0_DigestClause0_DigestClause0_DigestProp.call,
    hax_lib.prop.constructors.implies, hax_lib.prop.constructors.eq,
    hax_lib.prop.constructors.and, Result.holds] at ideal_law
  obtain ⟨leaf, node⟩ := ideal_law
  refine ⟨fun p a b x ha hb => ?_, fun p a b c d x h1 h2 => ?_⟩
  · have := leaf p a b
    simp_all [HaxProp.truth]
  · have := node p a b c d
    simp_all [HaxProp.truth]

end commonware_verification_merkle.element_spec
