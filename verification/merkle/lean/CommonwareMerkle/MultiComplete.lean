module

public import CommonwareMerkle.MultiHonestPeaks
public import CommonwareMerkle.MultiSelects
public import CommonwareMerkle.MultiReject
public import CommonwareMerkle.MultiSortNodes

/-! # `multi_completeness` returns `true` -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq bytes_eq_loop same)
open claims.terms environment.model environment.harness

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
  (ae : ∀ e, ∃ s, AE.as_ref e = ok s)

include law ae in
/-- From the honest nodes the peak list of `multi_root` is the list of honest peak digests. -/
theorem multiListN_honest (els : List (alloc.vec.Vec Std.U8)) (leaves : Std.U64)
    (inputs : multi.Multi E D) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law leaves = some peaks) (small : peaks.length ≤ 64)
    (valid : ValidFrom peaks.val 0 leaves.val) (hleaves : leaves.val = els.length)
    (hels : els.length ≤ U64.max) (entries : List (Std.U64 × D)) (hl : Lists inputs entries)
    (hent : ∀ e ∈ peakEntriesN law els peaks.val, e ∈ entries)
    (hc : Chosen ae els inputs) (hne : inputs.locations.length ≠ 0)
    (hlocs : ∀ j (hj : j < inputs.locations.length), inputs.locations.val[j].val < els.length) :
    multiListN law ae leaves inputs = some (peaks.val.map (peakDigestN law els)) := by
  have hpl : inputs.positions.length = inputs.digests.length := by
    have h1 := congrArg List.length hl.pos
    have h2 := congrArg List.length hl.dig
    simp only [Slice.length, List.length_map] at h1 h2 ⊢
    omega
  rw [multiListN, if_neg (by
    intro h
    rcases h with h | h | h | h | h
    · exact hne h
    · exact h hc.len
    · exact h hpl
    · exact h hc.asc
    · exact h hl.asc), hpk]
  simp only
  rw [if_pos ⟨small, valid⟩]
  have := multiPeaksN_honest law ae els inputs entries hl hc hels peaks.val 0 0 0 leaves.val
    (by simpa using valid) (by omega) (by omega)
    (fun j hj _ => ⟨by omega, by have := hlocs j hj; omega⟩) (by simpa using hent)
  simpa using this

set_option maxHeartbeats 4000000 in
theorem multi_completeness_true (law : Lawful H A nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (input : claims.inputs.MultiCompleteness E) :
    claims.multi_completeness H AE A nodes input ⦃ r =>
      r = true ⦄ := by
  obtain ⟨inactive, elementsV, locationsV, chosenV⟩ := input
  unfold claims.multi_completeness
  dsimp only
  generalize alloc.vec.Vec.deref elementsV = elements
  generalize alloc.vec.Vec.deref locationsV = locations
  generalize alloc.vec.Vec.deref chosenV = chosen
  step*
  case x => exact 0
  case n => exact leaves.val
  all_goals try (
    have hleaves : leaves.val = elements.length := by
      rw [leaves_post]; exact cast_len_u64 elements
    have hmax : elements.length ≤ Usize.max / 4 := by scalar_tac)
  case valid => simpa using b2_post.mp ‹b2 = true›
  case inside => scalar_tac
  case small =>
    have e := len_val peaks
    have := ‹¬peaks.len > 64#usize›
    have h : peaks.deref.length = peaks.val.length := by simp [Slice.length, deref_val]
    rw [h]
    scalar_tac
  case room => simp [alloc.vec.Vec.new]; scalar_tac
  case room' => simp [alloc.vec.Vec.new]; scalar_tac
  step*
  all_goals
    have hleaves : leaves.val = elements.length := by
      rw [leaves_post]; exact cast_len_u64 elements
    have hels : elements.length ≤ U64.max := by scalar_tac
    have hpk : peaksF law leaves = some peaks := by rw [← o_post]; exact ‹o = some peaks›
    have hsmall : peaks.length ≤ 64 := by
      have e := len_val peaks
      have := ‹¬peaks.len > 64#usize›
      scalar_tac
    have hvalid : ValidFrom peaks.val 0 leaves.val := by
      simpa [deref_val] using b2_post.mp ‹b2 = true›
    have hlist : list.deref.val = peaks.val.map (peakDigestN law elements.val) := by
      simpa [deref_val, alloc.vec.Vec.new] using positions_post2
    have hpos0 : positions.deref.val = (peakEntriesN law elements.val peaks.val).map Prod.fst := by
      simpa [deref_val, alloc.vec.Vec.new] using positions_post
    have hdig0 : digests.deref.val = (peakEntriesN law elements.val peaks.val).map Prod.snd := by
      simpa [deref_val, alloc.vec.Vec.new] using positions_post1
    have hlenS : sorted_positions.val.length = sorted_digests.val.length := sorted_positions_post
    have hpos : sorted_positions.deref.val =
        (sorted_positions.val.zip sorted_digests.val).map Prod.fst := by
      rw [List.map_fst_zip (le_of_eq hlenS), deref_val]
    have hdig : sorted_digests.deref.val =
        (sorted_positions.val.zip sorted_digests.val).map Prod.snd := by
      rw [List.map_snd_zip (le_of_eq hlenS.symm), deref_val]
    have hasc : AscFrom sorted_positions.deref.val 0 :=
      not_not.mp fun h => ‹¬b3 = true› (b3_post.mpr h)
    have hent : ∀ e ∈ peakEntriesN law elements.val peaks.val,
        e ∈ sorted_positions.val.zip sorted_digests.val := by
      intro e he
      apply sorted_positions_post2
      have hz : ∀ l : List (Std.U64 × D), (l.map Prod.fst).zip (l.map Prod.snd) = l := by
        intro l; induction l <;> simp_all
      rw [← hz (peakEntriesN law elements.val peaks.val)] at he
      simp only [List.drop_zero, hpos0, hdig0]
      exact he
    have hlen : locations.length = chosen.length := by
      by_contra h
      exact ‹¬(chosen.len != locations.len) = true›
        ((slice_len_bne chosen locations).mpr fun e => h e.symm)
    have hne : locations.length ≠ 0 := fun h => ‹¬locations.len = 0#usize› ((slice_len_zero _).mpr h)
    have hloc : AscFrom locations.val 0 :=
      not_not.mp fun h => ‹¬b = true› (b_post.mpr h)
    have hsel := b1_post.mp ‹b1 = true›
    have hc : Chosen ae elements.val
        ({ locations := locations, elements := chosen, positions := sorted_positions.deref,
           digests := sorted_digests.deref } : multi.Multi E D) :=
      ⟨hlen, hloc, fun j hj hc' => by
        obtain ⟨_, _, e⟩ := hsel j hj (Nat.zero_le _)
        exact e⟩
    have hml := multiListN_honest law ae elements.val leaves
      ({ locations := locations, elements := chosen, positions := sorted_positions.deref,
         digests := sorted_digests.deref } : multi.Multi E D) peaks hpk hsmall hvalid hleaves hels
      (sorted_positions.val.zip sorted_digests.val) ⟨hpos, hdig, hasc⟩ hent hc hne (fun j hj => (hsel j hj (Nat.zero_le _)).choose_spec.1)
    rw [hml] at o2_post
    have hfold : foldPeaksN law (peaks.val.map (peakDigestN law elements.val)) inactive.val =
        some folded := by
      rw [← hlist, ← ‹o1 = some folded›, o1_post]
    simp only [Option.bind_some, hfold, Option.map_some] at o2_post
    rw [← honest_post] at o2_post
  · rw [‹o2 = none›] at o2_post
    cases o2_post
  · have hroot : root = honest := by
      rw [‹o2 = some root›] at o2_post
      exact Option.some.inj o2_post
    exact r_post.mpr (by rw [hroot])

end commonware_verification_merkle.formal
