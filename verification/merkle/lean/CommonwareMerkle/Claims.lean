module

public import CommonwareMerkle.Pair
public import CommonwareMerkle.Honest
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
open claims.terms environment.model

open environment.extract claims

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

theorem completeness_true {E : Type _} (law : Lawful H A nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (input : claims.inputs.Completeness E) :
    completeness H AE A nodes input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨pos, height, start⟩, elementsV, index⟩ := input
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
    have full : Full ({ start := 0#u64, «end» := i2, elements, siblings := s } :
        range.Inputs E D) := ⟨rfl, by rw [i2_post]; exact hl⟩
    obtain ⟨c, hr⟩ := full_ok law ae pos height start _ 0 full hh fits r r_post
    rename_i hr'
    rw [hr] at hr'
    first
      | (simp at hr'; done)
      | (simp only [core.result.Result.Ok.injEq] at hr'
         subst hr'
         try simp only
         step*)
  all_goals first
    | (have := slice_length_le_u64 elements; scalar_tac; done)
    | (rw [i4_post, cast_usize_val elements i3 (by scalar_tac)]; scalar_tac; done)
    | skip
  all_goals
    have hi4 : i4.val = start.val + index.val := by
      rw [i4_post, cast_usize_val elements i3 (by scalar_tac)]; scalar_tac
    have hv : s1 = elemOf ae elements.val (start.val + index.val) := by
      rw [s1_post, t_post]; simp [elemOf, hi4, hloc]
    have hp : path.deref.val =
        pathN law (elemOf ae elements.val) pos height.val start.val index.val := by
      simp [alloc.vec.Vec.deref, b1_post1]
    have honest := reconN_honest law (elemOf ae elements.val) height.val pos start.val
      index.val [] [] hidx
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at honest
    have hplen : path.deref.length = height.val := by
      simp [hp, pathN_length]
    have recon : reconN law s1 path.deref.val pos height.val (i3.val - start.val) 0 =
        some (treeN law (elemOf ae elements.val) pos height.val start.val,
          path.deref.length) := by
      rw [show i3.val - start.val = index.val by scalar_tac, hv, hp, hplen]
      exact honest
  · rw [‹r1 = core.result.Result.Ok peaks›] at r1_post
    obtain ⟨d, hd, _, _, _, hrec⟩ := r1_post
    rw [recon] at hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec
    simp [t1_post, hd, hrec.1]
  · rw [‹r1 = core.result.Result.Err _›] at r1_post
    exact absurd ⟨hh, by scalar_tac, by scalar_tac, recon⟩ (r1_post _)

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
