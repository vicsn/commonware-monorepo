module

public import CommonwareMerkle.MultiClaim

/-! # `multi_rejects` returns `true`

`multi_root` returns `none` unless the proof selects an element, gives one element for each
selected location and one digest for each position, and has strictly ascending locations and
positions: `multi_list` fails on every input without these, so no root comes of it. Checked;
nothing here is trusted.
-/

set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open claims.terms model harness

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

theorem multiListN_none (law : Lawful H A nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (leaves : Std.U64) (locations : Slice Std.U64) (elements : Slice E) (positions : Slice Std.U64)
    (digests : Slice D)
    (h : locations.length = 0 ∨ locations.length ≠ elements.length ∨
      positions.length ≠ digests.length ∨ ¬AscFrom locations.val 0 ∨ ¬AscFrom positions.val 0) :
    multiListN law ae leaves
      { locations := locations, elements := elements, positions := positions,
        digests := digests } = none := by
  rw [multiListN, if_pos (by simpa using h)]

/-- A proof with one of the faults has no peak list, so no root. -/
theorem no_root (law : Lawful H A nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (leaves : Std.U64) (inactive : Std.Usize) (locations : Slice Std.U64) (elements : Slice E)
    (positions : Slice Std.U64) (digests : Slice D) (o : Option D) (v : D)
    (o_post : o = (multiListN law ae leaves
          { locations := locations, elements := elements, positions := positions,
            digests := digests }).bind
      fun l => Option.map (commitF law leaves inactive) (foldPeaksN law l ↑inactive))
    (h : locations.length = 0 ∨ locations.length ≠ elements.length ∨
      positions.length ≠ digests.length ∨ ¬AscFrom locations.val 0 ∨ ¬AscFrom positions.val 0)
    (ho : o = some v) : False := by
  rw [multiListN_none law ae leaves locations elements positions digests h] at o_post
  simp [o_post] at ho

theorem multi_rejects_true (law : Lawful H A nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (leaves : Std.U64) (inactive : Std.Usize) (locations : Slice Std.U64)
    (elements : Slice E) (positions : Slice Std.U64) (digests : Slice D) :
    claims.multi_rejects H AE A nodes leaves inactive locations elements positions digests ⦃ r =>
      r = true ⦄ := by
  unfold claims.multi_rejects
  dsimp only
  split
  · step*
    exact (no_root law ae leaves inactive locations elements positions digests _ _ o_post
      (Or.inl ((slice_len_zero _).mp ‹_›)) ‹_›).elim
  split
  · step*
    exact (no_root law ae leaves inactive locations elements positions digests _ _ o_post
      (Or.inr (Or.inl ((slice_len_bne _ _).mp ‹_›))) ‹_›).elim
  split
  · step*
    exact (no_root law ae leaves inactive locations elements positions digests _ _ o_post
      (Or.inr (Or.inr (Or.inl ((slice_len_bne _ _).mp ‹_›)))) ‹_›).elim
  step*
  split
  · step*
    exact (no_root law ae leaves inactive locations elements positions digests _ _ o_post
      (Or.inr (Or.inr (Or.inr (Or.inl (x_post.mp ‹_›))))) ‹_›).elim
  step*
  exact (no_root law ae leaves inactive locations elements positions digests _ _ o_post
    (Or.inr (Or.inr (Or.inr (Or.inr (malformed_post.mp ‹_›))))) ‹_›).elim

end commonware_verification_merkle.formal
