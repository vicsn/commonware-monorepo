module

public import CommonwareMerkle.Range

/-! # The honest structure, as production's range code rebuilds it

Over inputs that hold every leaf of the structure and no sibling, production's `range.rebuild`
returns the honest digest `treeN` of a subtree whose leaves are among the elements, and never
fails. `siblings` collects such digests into the honest opening `pathN`.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N} (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
  (ae : ∀ e, ∃ s, AE.as_ref e = ok s)

/-- The bytes of the element at index `i` of `els`, or the empty slice past its end. -/
noncomputable def elemOf (els : List E) (i : Nat) : Slice Std.U8 :=
  if h : i < els.length then elemF ae els[i] else alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)

/-- Over the range of every leaf, `rebuildN` of a subtree whose leaves are among the elements is
its honest digest, and reads no sibling. -/
theorem rebuildN_full (els : List E) (sibs : List D) (fit : els.length ≤ U64.max) :
    ∀ (n : Nat) (p : Std.U64) (f c : Nat), n < 64 → f + 2 ^ n ≤ els.length →
      rebuildN law ae 0 els.length els sibs p n f c =
        some (treeN law (elemOf ae els) p n f, c) := by
  intro n
  induction n with
  | zero =>
    intro p f c _ hin
    simp only [Nat.pow_zero] at hin
    rw [rebuildN]
    simp [treeN, elemOf, show f < els.length by omega]
  | succ n ih =>
    intro p f c hn hin
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have := Nat.two_pow_pos n
    rw [rebuildN, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by simp only [Nat.add_sub_cancel]; omega)]
    simp only [Nat.add_sub_cancel]
    rw [ih _ f c (by omega) (by omega)]
    simp only
    rw [ih _ (f + 2 ^ n) c (by omega) (by omega)]
    simp [treeN]

/-- The inputs hold every leaf of the structure: the range starts at location 0 and ends after
the last element. -/
def Full (all : range.Inputs E D) : Prop :=
  all.start.val = 0 ∧ all.end.val = all.elements.length

/-- Over inputs that hold every leaf, a result of `rebuild` is the honest digest of a subtree
whose leaves are among the elements. -/
theorem full_ok (p : Std.U64) (height : Std.U32) (first : Std.U64)
    (all : range.Inputs E D) (cursor : Nat) (full : Full all) (bound : height.val < 64)
    (inside : first.val + 2 ^ height.val ≤ all.elements.length)
    (r : core.result.Result (D × Std.Usize) element.Error)
    (post : okOf r = rebuildN law ae all.start.val all.end.val all.elements.val
      all.siblings.val p height.val first.val cursor) :
    ∃ c, r = .Ok (treeN law (elemOf ae all.elements.val) p height.val first.val, c) := by
  have hfit := slice_length_le_u64 all.elements
  have hfull := rebuildN_full law ae all.elements.val all.siblings.val hfit height.val p
    first.val cursor bound inside
  rw [full.1, full.2, show all.elements.length = all.elements.val.length from rfl, hfull] at post
  cases r with
  | Ok x =>
    rcases x with ⟨d, c⟩
    simp only [okOf, Option.some.injEq, Prod.mk.injEq] at post
    exact ⟨c, by simp [post.1]⟩
  | Err e => simp [okOf] at post

set_option maxHeartbeats 1000000 in
include law ae in
/-- Over inputs that hold every leaf, `siblings` appends `pathN` to `out`. -/
@[step] theorem siblings.spec (pos : Std.U64) (height : Std.U32) (first : Std.U64)
    (all : range.Inputs E D) (offset : Std.U64) (out : alloc.vec.Vec D)
    (full : Full all) (bound : height.val < 64)
    (inside : first.val + 2 ^ height.val ≤ all.elements.length)
    (offb : offset.val < 2 ^ height.val) (room : out.length + height.val ≤ 64) :
    siblings H AE nodes pos height first all offset out ⦃ r =>
      r.1 = true ∧ r.2.val =
        out.val ++ pathN law (elemOf ae all.elements.val) pos height.val first.val offset.val ⦄ := by
  unfold siblings
  step*
  all_goals first
    | (have := pow_halves ‹1 ≤ _› ‹_ = _ - 1›; have := slice_length_le_u64 all.elements
       scalar_tac)
    | skip
  · simp [pathN]
  all_goals
    obtain ⟨c, hr⟩ := full_ok law ae _ i _ all 0 full (by scalar_tac)
      (by have := pow_halves ‹1 ≤ _› ‹_ = _ - 1›; scalar_tac) r r_post
    rename_i hr'
    rw [hr] at hr'
    first
      | (simp at hr'; done)
      | (simp only [core.result.Result.Ok.injEq] at hr'
         subst hr'
         try simp only
         step*)
  all_goals
    have hp2 := pow_halves ‹1 ≤ _› ‹_ = _ - 1›
    have hh : height.val = i.val + 1 := by omega
    have hc : childrenN law pos (i.val + 1) = (left, right) := by
      rw [← hh, childrenN_eq, left_post]
    clear i_post
  all_goals try
    (have hl := congrArg List.length b_post1
     simp only [List.length_append, pathN_length] at hl)
  all_goals try
    (have hl2 := congrArg List.length out1_post
     simp only [List.length_append, List.length_singleton] at hl2)
  all_goals first
    | (have hlt : i.val < height.val := by omega
       clear hh hp2 hc
       simp only [alloc.vec.Vec.length] at room ⊢; scalar_tac; done)
    | (rw [hp2] at offb inside; clear hh hp2 hc; scalar_tac; done)
    | skip
  · rw [out2_post, b_post1, hh, pathN, hc,
      if_pos (by rw [← half_post]; exact ‹offset < half›)]
    simp [i1_post, half_post]
  · refine ⟨by assumption, ?_⟩
    rw [r_post, out1_post, hh, pathN, hc,
      if_neg (by rw [← half_post]; exact ‹¬offset < half›)]
    simp [i1_post, i2_post, half_post]
termination_by height.val
decreasing_by all_goals scalar_decr_tac

end commonware_verification_merkle.formal
