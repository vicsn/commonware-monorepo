module

public import CommonwareMerkle.Pair
public import CommonwareVerification.Result

/-! # The Rust claims hold

Proves that `completeness`, `binding` and `root_binding` of
`storage/src/merkle/formal/claims.rs` return `true` for a lawful `Nodes`; `Holds.lean` states
them as `#check_claims` requires.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result CommonwareVerification

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model environment.harness

open environment.extract claims

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

theorem completeness_true (law : Lawful H A nodes) (input : claims.inputs.Completeness) :
    completeness H A nodes input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨p, height, start⟩, elementsV, index⟩ := input
  unfold completeness
  dsimp only
  generalize alloc.vec.Vec.deref elementsV = elements
  simp only [same_eq law, one_peak_eq, bind_ok]
  step*
  all_goals
    obtain ⟨hh, fits⟩ := b_post.mp ‹_›
    have hl := cast_len_u64 elements
    have hidx : index.val < 2 ^ height.val := by
      rw [← i_post]; exact Nat.lt_of_not_le ‹¬index ≥ i›
    have hloc : start.val + index.val < elements.length := by omega
  · have := slice_length_le_u64 elements; scalar_tac
  · rw [i2_post, cast_usize_val elements i1 (by scalar_tac)]; scalar_tac
  all_goals
    have hi2 : i2.val = start.val + index.val := by
      rw [i2_post, cast_usize_val elements i1 (by scalar_tac)]; scalar_tac
    have hv : v.deref = elemAt elements.val (start.val + index.val) := by
      rw [v_post]; simp [elemAt, hi2, List.getD_eq_getElem?_getD, hloc]
    have hp : path.deref.val = pathN law elements.val p height.val start.val index.val := by
      simp [alloc.vec.Vec.deref, path_post]
    have honest := reconN_honest law elements.val height.val p start.val index.val [] [] hidx
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at honest
    have hplen : path.deref.length = height.val := by
      simp [hp, pathN_length]
    have recon : reconN law v.deref path.deref.val p height.val (i1.val - start.val) 0 =
        some (peak, path.deref.length) := by
      rw [show i1.val - start.val = index.val by scalar_tac, hv, hp, hplen]
      simpa [peak_post] using honest
  · rw [‹r = core.result.Result.Ok peaks›] at r_post
    obtain ⟨d, hd, _, _, _, hrec⟩ := r_post
    rw [recon] at hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec
    simp [t_post, hd, hrec.1]
  · rw [‹r = core.result.Result.Err _›] at r_post
    exact absurd ⟨hh, by scalar_tac, by scalar_tac, recon⟩ (r_post peak)

theorem binding_true (law : Lawful H A nodes) (input : claims.inputs.Binding D) :
    binding H A nodes input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨p, height, start⟩, location, ⟨aV, paV⟩, ⟨bV, pbV⟩⟩ := input
  unfold binding
  dsimp only
  generalize alloc.vec.Vec.deref aV = a
  generalize alloc.vec.Vec.deref paV = pa
  generalize alloc.vec.Vec.deref bV = b
  generalize alloc.vec.Vec.deref pbV = pb
  simp only [one_peak_eq, bind_ok]
  step*

theorem root_binding_true (law : Lawful H A nodes) (input : claims.inputs.RootBinding D) :
    root_binding H A nodes input ⦃ r => r = true ⦄ := by
  obtain ⟨location, ⟨aV, ⟨na, ia, daV⟩⟩, ⟨bV, ⟨nb, ib, dbV⟩⟩⟩ := input
  unfold root_binding
  dsimp only
  generalize alloc.vec.Vec.deref aV = a
  generalize alloc.vec.Vec.deref daV = da
  generalize alloc.vec.Vec.deref bV = b
  generalize alloc.vec.Vec.deref dbV = db
  step*
  all_goals
    have hn : na = nb := ‹_›
    subst hn
    obtain ⟨c, hc, hcol⟩ := o_post
      (Or.inr (Or.inr ‹¬ia = ib›)) ra rb (r_post ra ‹_›).1 (r_post ra ‹_›).2 (r1_post rb ‹_›).1 (r1_post rb ‹_›).2
      (b2_post.mp ‹_›)
  · simp_all
  · simp_all

end commonware_verification_merkle.formal
