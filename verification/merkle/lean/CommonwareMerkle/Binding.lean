module

public import CommonwareMerkle.Peak

/-! # Two accepted openings of different elements give a collision

Specs of `bytes_eq` from `cryptography/src/formal/environment.rs` and `is_collision` from
`storage/src/merkle/formal/claims/terms.rs`, and of
`differs` from `storage/src/merkle/formal/environment/extract.rs`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model environment.harness

open environment.extract

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- `bytes_eq` decides equality. -/
@[step] theorem bytes_eq.spec (a b : Slice Std.U8) :
    bytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold bytes_eq
  exact CommonwareVerification.slice_eq_u8.spec a b

theorem spec_exists {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

section Walk

variable (law : Lawful H A nodes)
include law

theorem same_eq (a b : D) : same A a b = ok (decide (viewF law a = viewF law b)) := by
  unfold same
  rw [view_eq law a, view_eq law b]
  simp only [bind_ok, CommonwareVerification.slice_eq_u8_ok]

/-- `same` compares the bytes of two digests. -/
@[step] theorem same.spec (a b : D) :
    same A a b ⦃ r => (r = true ↔ viewF law a = viewF law b) ⦄ := by
  rw [same_eq law]; simp

/-- What a collision of the elements `a` and `b` means for the lawful hash: different inputs
whose digests have the same bytes. Digest inputs differ when their bytes do. -/
def Collides (a b : Slice Std.U8) : Collision D → Prop
  | .Leaf p => a ≠ b ∧ viewF law (leafF law p a) = viewF law (leafF law p b)
  | .Node p w x y z => ¬(viewF law w = viewF law y ∧ viewF law x = viewF law z) ∧
      viewF law (nodeF law p w x) = viewF law (nodeF law p y z)
  | .Fold w x y z => ¬(viewF law w = viewF law y ∧ viewF law x = viewF law z) ∧
      viewF law (foldF law w x) = viewF law (foldF law y z)
  | .Commit n i f m j g => ¬(n = m ∧ i = j ∧ viewF law f = viewF law g) ∧
      viewF law (commitF law n i f) = viewF law (commitF law m j g)

@[step] theorem differs.spec (da db la ra lb rb : D) :
    differs A da db la ra lb rb ⦃ r =>
      (r = true ↔ (viewF law da = viewF law db ∧
        ¬(viewF law la = viewF law lb ∧ viewF law ra = viewF law rb))) ⦄ := by
  unfold differs
  simp only [same_eq law]
  by_cases h1 : viewF law da = viewF law db <;> by_cases h2 : viewF law la = viewF law lb <;>
    by_cases h3 : viewF law ra = viewF law rb <;> simp [h1, h2, h3]

/-- One node of the walk: keep the collision found below, or record this node if its inputs
differ while its digests agree. Either way a collision is found when the elements differ and
the digests agree, given that equal child digests on the path below already force one. -/
theorem found_step (a b : Slice Std.U8) (r5 : Option (Collision D)) (p : Std.U64)
    (w x y z u v : D)
    (ih1 : ∀ c, r5 = some c → Collides law a b c)
    (ih2 : a ≠ b → viewF law u = viewF law v → r5 ≠ none)
    (hu : viewF law w = viewF law y ∧ viewF law x = viewF law z → viewF law u = viewF law v)
    (here : Bool)
    (here_post : here = true ↔ (viewF law (nodeF law p w x) = viewF law (nodeF law p y z) ∧
      ¬(viewF law w = viewF law y ∧ viewF law x = viewF law z))) :
    (∀ c, (match r5 with
        | some c => some c
        | none => if here = true then some (Collision.Node p w x y z) else none) = some c →
        Collides law a b c) ∧
      (a ≠ b → viewF law (nodeF law p w x) = viewF law (nodeF law p y z) →
        (match r5 with
          | some c => some c
          | none => if here = true then some (Collision.Node p w x y z) else none) ≠ none) := by
  cases r5 with
  | some c => simpa using ih1
  | none =>
    constructor
    · intro c hc
      by_cases h : here = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        exact ⟨(here_post.mp h).2, (here_post.mp h).1⟩
      · simp [h] at hc
    · intro differ same
      by_cases inputs : viewF law w = viewF law y ∧ viewF law x = viewF law z
      · exact absurd rfl (ih2 differ (hu inputs))
      · simp [here_post.mpr ⟨same, inputs⟩]

/-- `is_collision` accepts every real collision. -/
@[step] theorem is_collision.spec (a b : Slice Std.U8) (c : Collision D)
    (real : Collides law a b c) :
    is_collision H A nodes a b c ⦃ r => r = true ⦄ := by
  unfold is_collision
  cases c <;> simp only [Collides] at real <;> step*
  all_goals simp_all

end Walk

end commonware_verification_merkle.formal
