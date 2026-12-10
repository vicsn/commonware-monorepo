module

public import CommonwareMerkle.MultiRebuild
public import CommonwareMerkle.Honest

/-! # `selects`

The extracted `selects` in `storage/src/merkle/formal/claims/terms.rs` checks that the chosen elements are the
elements of the structure at the selected locations. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {N D E : Type _}

/-- `selects` checks that `chosen` holds the elements at `locations` from `k` on. -/
@[step] theorem selects.spec {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (chosen : Slice E) (locations : Slice Std.U64)
    (elements : Slice E) (k : Std.Usize) :
    formal.claims.terms.selects AE chosen locations elements k ⦃ r =>
      (r = true ↔ ∀ j (hj : j < locations.length), k.val ≤ j →
        ∃ hc : j < chosen.length, locations.val[j].val < elements.length ∧
          elemF ae chosen.val[j] = elemOf ae elements.val locations.val[j].val) ⦄ := by
  unfold formal.claims.terms.selects
  step*
  · -- chosen is too short
    constructor
    · intro h; cases h
    · intro H
      obtain ⟨hc, _⟩ := H k.val (by scalar_tac) le_rfl
      scalar_tac
  · -- a location past the elements
    have hl := cast_len_u64 elements
    have hkl : k.val < locations.val.length := by scalar_tac
    have hkc : k.val < chosen.val.length := by scalar_tac
    constructor
    · intro h; cases h
    · intro H
      obtain ⟨hc, hlt, _⟩ := H k.val (by scalar_tac) le_rfl
      have : location.val = locations.val[k.val].val := by rw [location_post]
      scalar_tac
  · -- the location is an index
    have hl := cast_len_u64 elements
    have hkl : k.val < locations.val.length := by scalar_tac
    have hkc : k.val < chosen.val.length := by scalar_tac
    rw [i4_post, cast_usize_val elements location (by scalar_tac)]
    scalar_tac
  · -- the first entry matches
    have hl := cast_len_u64 elements
    have hkl : k.val < locations.val.length := by scalar_tac
    have hkc : k.val < chosen.val.length := by scalar_tac
    have hloc : location.val < elements.length := by scalar_tac
    have hi4 : i4.val = location.val := by
      rw [i4_post]; exact cast_usize_val elements location hloc
    have hat : elemF ae chosen.val[k.val] = elemOf ae elements.val locations.val[k.val].val := by
      have e1 : location.val = locations.val[k.val].val := by rw [location_post]
      have e2 : t = chosen.val[k.val] := by rw [t_post]
      have hloc' : location.val < elements.val.length := hloc
      rw [← e1, ← e2, ← s_post, b_post.mp ‹_›, s1_post, t1_post]
      simp [elemOf, hi4, hloc']
    constructor
    · intro hr j hj hkj
      by_cases hjk : j = k.val
      · subst hjk
        exact ⟨by scalar_tac, by scalar_tac, hat⟩
      · exact (r_post.mp hr) j hj (by scalar_tac)
    · intro H
      exact r_post.mpr fun j hj hkj => H j hj (by scalar_tac)
  · -- the first entry differs
    have hl := cast_len_u64 elements
    have hkl : k.val < locations.val.length := by scalar_tac
    have hkc : k.val < chosen.val.length := by scalar_tac
    have hloc : location.val < elements.length := by scalar_tac
    have hi4 : i4.val = location.val := by
      rw [i4_post]; exact cast_usize_val elements location hloc
    constructor
    · intro h; cases h
    · intro H
      obtain ⟨hc, _, heq⟩ := H k.val (by scalar_tac) le_rfl
      refine absurd (b_post.mpr ?_) ‹¬b = true›
      have e1 : location.val = locations.val[k.val].val := by rw [location_post]
      have e2 : t = chosen.val[k.val] := by rw [t_post]
      have hloc' : location.val < elements.val.length := hloc
      rw [s_post, e2, heq, s1_post, t1_post, ← e1]
      simp [elemOf, hi4, hloc']
termination_by locations.length - k.val
decreasing_by all_goals scalar_decr_tac

end commonware_verification_merkle.formal
