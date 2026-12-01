module

public import CommonwareMerkle.Gen.Funs

/-! # The assumption

`Lawful` is the only assumption of the theorems in `CommonwareMerkle.lean`, and an auditor reads
it with them: the operations of the extracted `Nodes` trait return on every input, and `==` on
digests decides equality. The hash is not assumed collision resistant.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.spec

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

end commonware_verification_merkle.spec
