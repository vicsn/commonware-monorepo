module

public import CommonwareMerkle.MultiClaim

/-! # The specification of `descends`

`descends` says that a list of positions or locations is not strictly ascending, as `multi_completeness`
states it. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq bytes_eq_loop same)
open claims.terms environment.model environment.harness

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- `descends` finds an entry that is not below the next exactly when the entries from `i` on
are not strictly ascending. -/
@[step] theorem descends.spec (l : Slice Std.U64) (i : Std.Usize) (room : i.val < Usize.max) :
    descends l i ⦃ b => (b = true ↔ ¬AscFrom l.val i.val) ⦄ := by
  unfold descends
  step*
  · constructor
    · intro h; cases h
    · intro H; exact (H fun j hj hij => by scalar_tac).elim
  · constructor
    · intro _ H
      have := H i.val (by scalar_tac) le_rfl
      have e1 : ∀ h, l.val[i.val]'h = i3 := by intro h; rw [i3_post]
      have e2 : ∀ h, l.val[i.val + 1]'h = i4 := by intro h; simp only [i4_post, i1_post]
      rw [e1, e2] at this
      clear H e1 e2
      scalar_tac
    · intro _; trivial
  · rw [b_post]
    constructor
    · intro H H2
      apply H
      intro j hj hij
      exact H2 j hj (by scalar_tac)
    · intro H H2
      apply H
      intro j hj hij
      by_cases hji : j = i.val
      · have e1 : ∀ h, l.val[j]'h = i3 := by intro h; simp only [i3_post, hji]
        have e2 : ∀ h, l.val[j + 1]'h = i4 := by intro h; simp only [i4_post, i1_post, hji]
        rw [e1, e2]; scalar_tac
      · exact H2 j hj (by scalar_tac)
termination_by l.length - i.val
decreasing_by all_goals scalar_decr_tac

end commonware_verification_merkle.formal
