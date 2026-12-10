module

public import CommonwareMerkle.Binding

/-! # Two accepted single-element proofs of different elements give a collision

Models of production's peak bagging (`fold_from`, `bag_back`, `fold_peaks`, `peak_list`,
`opened_peaks`), what `root_folded` and `root_digest` accept, and the spec of `extract_commit` from
`storage/src/merkle/formal/environment/extract.rs`. Checked; nothing here is trusted.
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

section Models

variable (law : Lawful H A nodes)

/-- What `fold_from` computes: `l[i..e]` folded into `acc`, oldest first. -/
noncomputable def foldFromN (l : List D) (acc : D) (i e : Nat) : Option D :=
  if i ≥ e then some acc
  else if h : i < l.length then foldFromN l (foldF law acc l[i]) (i + 1) e
  else none
termination_by e - i

/-- What `bag_back` computes: `l[i..]` bagged from the newest to the oldest. -/
noncomputable def bagBackN (l : List D) (i : Nat) (inside : i < l.length) : D :=
  if h : i + 1 < l.length then foldF law l[i] (bagBackN l (i + 1) h) else l[i]
termination_by l.length - i

/-- What `fold_peaks` computes. -/
noncomputable def foldPeaksN (l : List D) (toFold : Nat) : Option D :=
  if h : l = [] then none
  else
    let pre := if toFold = 0 then 1 else toFold
    if pre > l.length then none
    else if backwardF law then
      match foldFromN law l (l[0]'(List.length_pos_iff.mpr h)) 1 pre with
      | none => none
      | some acc =>
        if h2 : pre < l.length then some (foldF law acc (bagBackN law l pre h2)) else some acc
    else foldFromN law l (l[0]'(List.length_pos_iff.mpr h)) 1 l.length

end Models

section Production

variable (law : Lawful H A nodes)
include law

@[step] theorem fold_from.spec (acc : D) (peaks : Slice D) (i e : Std.Usize) :
    element.fold_from H nodes acc peaks i e ⦃ o => o = foldFromN law peaks.val acc i.val e.val ⦄ := by
  unfold element.fold_from
  step*
  · rw [foldFromN, if_pos (by scalar_tac)]
  · rw [foldFromN, if_neg (by scalar_tac), dif_neg (by scalar_tac)]
  · have lt : i.val < peaks.val.length := by scalar_tac
    rw [o_post]
    conv_rhs => rw [foldFromN, if_neg (by scalar_tac), dif_pos lt]
    rw [i2_post, acc1_post, t_post]
termination_by e.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem bag_back.spec (peaks : Slice D) (i : Std.Usize) (inside : i.val < peaks.length) :
    element.bag_back H nodes peaks i ⦃ d => d = bagBackN law peaks.val i.val inside ⦄ := by
  unfold element.bag_back
  step*
  · rw [bagBackN, dif_neg (by scalar_tac), d_post]
  · rw [bagBackN, dif_pos (by scalar_tac), d_post, t_post, rest_post]
    simp [i1_post]
termination_by peaks.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem fold_peaks.spec (toFold : Std.Usize) (peaks : Slice D) :
    element.fold_peaks H nodes toFold peaks ⦃ o => o = foldPeaksN law peaks.val toFold.val ⦄ := by
  unfold element.fold_peaks
  step*
  · have : peaks.val = [] := by simp_all
    rw [foldPeaksN, dif_pos this]
  all_goals try (split <;> step*)
  all_goals
    have ne : peaks.val ≠ [] := fun h => by simp_all
    rw [foldPeaksN, dif_neg ne]
    first
      | (have hv : toFold.val = 0 := by simp_all
         simp only [hv, ↓reduceIte])
      | (have hv : toFold.val ≠ 0 := fun h =>
           ‹¬toFold = 0#usize› (UScalar.eq_of_val_eq (by simpa using h))
         simp only [hv, ↓reduceIte])
    subst_vars
    try replace o_post := o_post.symm
    simp_all
  all_goals first
    | (intro; scalar_tac)
    | scalar_tac
    | (refine ⟨by scalar_tac, fun h => absurd h (by scalar_tac)⟩)

end Production

section PeakList

/-- The first loop of `peak_list` copies `digests[i..before]`. -/
@[step] theorem peak_list_loop0.spec (digests : Slice D) (before : Std.Usize)
    (peaks : alloc.vec.Vec D) (i : Std.Usize) (le : i.val ≤ before.val)
    (fits : before.val ≤ digests.length) (sofar : peaks.val = digests.val.take i.val) :
    element.peak_list_loop0 digests before peaks i ⦃ r =>
      r.1.val = digests.val.take before.val ∧ r.2.val = before.val ⦄ := by
  unfold element.peak_list_loop0
  step*
  have lt : i.val < digests.val.length := by scalar_tac
  rw [peaks1_post, sofar, i1_post, List.take_add_one, List.getElem?_eq_getElem lt, t_post]
  rfl
termination_by before.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The second loop of `peak_list` copies `digests[i..before + after]`. -/
@[step] theorem peak_list_loop1.spec (digests : Slice D) (before after : Std.Usize)
    (peaks : alloc.vec.Vec D) (i : Std.Usize) (le : before.val ≤ i.val)
    (le2 : i.val ≤ before.val + after.val) (fits : before.val + after.val ≤ digests.length)
    (room : digests.length < Usize.max) (len : peaks.val.length = i.val + 1)
    (sofar : peaks.val.drop (before.val + 1) =
      (digests.val.drop before.val).take (i.val - before.val)) :
    element.peak_list_loop1 digests before after peaks i ⦃ r =>
      r.val = peaks.val.take (before.val + 1) ++ (digests.val.drop before.val).take after.val ⦄ := by
  unfold element.peak_list_loop1
  step*
  · simp [peaks1_post, len, i2_post]
  · have lt : i.val < digests.val.length := by scalar_tac
    rw [peaks1_post, List.drop_append_of_le_length (by omega), sofar, i2_post,
      show i.val + 1 - before.val = (i.val - before.val) + 1 by omega, List.take_add_one,
      List.getElem?_drop, show before.val + (i.val - before.val) = i.val by omega,
      List.getElem?_eq_getElem lt, t_post]
    rfl
  · rw [r_post, peaks1_post, List.take_append_of_le_length (by omega)]
  · have last : i.val = before.val + after.val := by scalar_tac
    conv_lhs => rw [← List.take_append_drop (before.val + 1) peaks.val, sofar]
    rw [show i.val - before.val = after.val by omega]
termination_by before.val + after.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- `peak_list` puts `peak` between the first `before` digests and the next `after`. -/
@[step] theorem peak_list.spec (C : core.marker.Copy D) (digests : Slice D)
    (before after : Std.Usize) (peak : D) (fits : before.val + after.val ≤ digests.length)
    (room : digests.length < Usize.max) :
    element.peak_list C digests before after peak ⦃ r =>
      r.val = digests.val.take before.val ++ peak ::
        (digests.val.drop before.val).take after.val ⦄ := by
  unfold element.peak_list
  step*
  all_goals have lenb : (List.take before.val digests.val).length = before.val :=
    List.length_take_of_le (by scalar_tac)
  · simp [alloc.vec.Vec.new]
  · simp [peaks1_post, peaks_post, peaks_post1, lenb]
  · simp [peaks1_post, peaks_post, peaks_post1, lenb]
  · rw [r_post, peaks1_post, peaks_post, List.take_of_length_le (by simp [lenb])]
    simp

end PeakList

section Opened

variable (law : Lawful H A nodes)

/-- The peak list of a layout, with `peak` between the first `before` digests and the next
`after`. -/
def peakListN (l : element.Layout) (digests : List D) (peak : D) : List D :=
  digests.take l.before.val ++ peak :: (digests.drop l.before.val).take l.after.val

/-- With layout `l`, `e` at `location` and the proof's `digests` rebuild the opened peak as
`peak`, reading every digest after the peak list. -/
def Opens (l : element.Layout) (location : Std.U64) (e : Slice Std.U8) (digests : Slice D)
    (peak : D) : Prop :=
  l.height.val < 64 ∧ l.start.val ≤ location.val ∧
    location.val - l.start.val < 2 ^ l.height.val ∧
    l.before.val + l.after.val ≤ digests.length ∧
    reconN law e digests.val l.position l.height.val (location.val - l.start.val)
      (l.before.val + l.after.val) = some (peak, digests.length)

include law

/-- `opened_peaks` returns the peak list exactly when the opening `Opens` a peak. -/
@[step] theorem opened_peaks.spec (layout : element.Layout) (location : Std.U64)
    (e : Slice Std.U8) (digests : Slice D) (room : digests.length < Usize.max) :
    element.opened_peaks H nodes layout location e digests ⦃ r =>
      match r with
      | .Ok peaks => ∃ peak, Opens law layout location e digests peak ∧
          peaks.val = peakListN layout digests.val peak
      | .Err _ => ∀ peak, ¬Opens law layout location e digests peak ⦄ := by
  unfold element.opened_peaks
  step*
  all_goals first
    | (intro peak ⟨_, _, _, _, _⟩; scalar_tac)
    | skip
  all_goals first
    | (intro peak h
       obtain ⟨_, _, _, _, hr⟩ := h
       rw [← i3_post, ← i5_post, ← o_post, ‹o = none›] at hr
       simp at hr)
    | skip
  rename_i ho
  subst ho
  rcases p with ⟨peak, cursor⟩
  simp only [Option.map_some] at o_post
  by_cases same : cursor = digests.len
  · have hc : cursor.val = digests.length := by rw [same]; simp
    simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have fits : layout.before.val + layout.after.val ≤ digests.length := by scalar_tac
    step*
    refine ⟨peak, ⟨by scalar_tac, by scalar_tac, by scalar_tac, fits, ?_⟩, v_post⟩
    rw [← i3_post, ← i5_post, ← o_post, hc]
  · have differ : cursor.val ≠ digests.val.length := fun h =>
      same (UScalar.eq_of_val_eq (by simpa using h))
    try simp only [Std.WP.spec_ok] at *
    simp [differ]
    intro peak' h
    obtain ⟨_, _, _, _, hr⟩ := h
    rw [← i3_post, ← i5_post, ← o_post] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    exact differ hr.2

omit law in
/-- The peak list of a lone peak is that peak. -/
theorem peak_list_one (C : core.marker.Copy D) (digests : Slice D) (peak : D) :
    element.peak_list C digests 0#usize 0#usize peak ⦃ r => r.val = [peak] ⦄ := by
  unfold element.peak_list element.peak_list_loop0
  simp only [show ¬(0#usize < 0#usize) by scalar_tac, ↓reduceIte, bind_ok]
  step
  unfold element.peak_list_loop1
  step*

omit law in
theorem one_peak_eq (p : Std.U64) (height : Std.U32) (start : Std.U64) :
    one_peak p height start = ok ⟨0#usize, 0#usize, p, height, start, 0#usize⟩ := rfl

/-- `opened_peaks` with the layout of a lone peak returns that peak exactly when its checks pass
and `reconN` reads every sibling. -/
@[step] theorem opened_one.spec (p : Std.U64) (height : Std.U32) (start location : Std.U64)
    (e : Slice Std.U8) (s : Slice D) :
    element.opened_peaks H nodes ⟨0#usize, 0#usize, p, height, start, 0#usize⟩ location e s ⦃ r =>
      match r with
      | .Ok v => ∃ d, v.val = [d] ∧ height.val < 64 ∧ start.val ≤ location.val ∧
          location.val - start.val < 2 ^ height.val ∧
          reconN law e s.val p height.val (location.val - start.val) 0 = some (d, s.length)
      | .Err _ => ∀ d, ¬(height.val < 64 ∧ start.val ≤ location.val ∧
          location.val - start.val < 2 ^ height.val ∧
          reconN law e s.val p height.val (location.val - start.val) 0 = some (d, s.length)) ⦄ := by
  unfold element.opened_peaks
  simp only
  step*
  · intro d ⟨_, _, _, hr⟩
    rw [← i3_post, show (0 : Nat) = i5.val by scalar_tac, ← o_post, ‹o = none›] at hr
    simp at hr
  · rename_i ho
    subst ho
    rcases p with ⟨peak, cursor⟩
    simp only [Option.map_some] at o_post
    have hr : reconN law e s.val p height.val (location.val - start.val) 0 =
        some (peak, cursor.val) := by
      rw [← i3_post, show (0 : Nat) = i5.val by scalar_tac, ← o_post]
    by_cases same : cursor = s.len
    · have hc : cursor.val = s.length := by rw [same]; simp
      show (if (cursor != s.len) = true then _ else _) ⦃ _ ⦄
      rw [if_neg (by simp [same])]
      step with peak_list_one
      exact ⟨peak, v_post, by scalar_tac, by scalar_tac, by scalar_tac, by rw [hr, hc]⟩
    · have differ : cursor.val ≠ s.val.length := fun h =>
        same (UScalar.eq_of_val_eq (by simpa using h))
      show (if (cursor != s.len) = true then _ else _) ⦃ _ ⦄
      rw [if_pos (by simpa using same)]
      simp only [Std.WP.spec_ok]
      intro d ⟨_, _, _, h⟩
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact differ h.2

end Opened

section RootDigest

variable (law : Lawful H A nodes)

/-- A single-element proof of `e` at `location`, with `n` leaves, `i` inactive peaks and
`digests`, gives `root`. -/
def Accepts (n : Std.U64) (i : Std.Usize) (location : Std.U64) (e : Slice Std.U8)
    (digests : Slice D) (root : D) : Prop :=
  ∃ l peak folded, layoutF law n i location = some l ∧ Opens law l location e digests peak ∧
    foldPeaksN law (peakListN l digests.val peak) l.to_fold.val = some folded ∧
    root = commitF law n i folded

include law

/-- The peaks of a single-element proof of `e` at `location`, with `n` leaves, `i` inactive peaks
and `digests`, fold to `folded`. -/
def Folds (n : Std.U64) (i : Std.Usize) (location : Std.U64) (e : Slice Std.U8)
    (digests : Slice D) (folded : D) : Prop :=
  ∃ l peak, layoutF law n i location = some l ∧ Opens law l location e digests peak ∧
    foldPeaksN law (peakListN l digests.val peak) l.to_fold.val = some folded

theorem accepts_iff {n : Std.U64} {i : Std.Usize} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {root : D} :
    Accepts law n i location e digests root ↔
      ∃ folded, Folds law n i location e digests folded ∧ root = commitF law n i folded :=
  ⟨fun ⟨l, peak, folded, hl, op, hf, hr⟩ => ⟨folded, ⟨l, peak, hl, op, hf⟩, hr⟩,
    fun ⟨folded, ⟨l, peak, hl, op, hf⟩, hr⟩ => ⟨l, peak, folded, hl, op, hf, hr⟩⟩

theorem folds_unique {n : Std.U64} {i : Std.Usize} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {f g : D} (hf : Folds law n i location e digests f)
    (hg : Folds law n i location e digests g) : f = g := by
  obtain ⟨l, p, hl, op, hf⟩ := hf
  obtain ⟨l', q, hl', oq, hg⟩ := hg
  rw [hl] at hl'
  cases hl'
  have := op.2.2.2.2.symm.trans oq.2.2.2.2
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  rw [this.1, hg] at hf
  exact (Option.some.inj hf).symm

include law

/-- Production's `root_folded` accepts exactly a location below the leaf count whose proof
`Folds`. -/
@[step] theorem root_folded.spec (n : Std.U64) (i : Std.Usize) (location : Std.U64)
    (e : Slice Std.U8) (digests : Slice D) (room : digests.length < Usize.max) :
    element.root_folded H nodes n i location e digests ⦃ r =>
      ∀ folded, r = .Ok folded ↔
        (location.val < n.val ∧ Folds law n i location e digests folded) ⦄ := by
  unfold element.root_folded
  step*
  all_goals intro folded'
  · simp only [reduceCtorEq, false_iff, not_and]
    rintro _ ⟨l, _, hl, _⟩
    rw [← o_post, ‹o = none›] at hl
    cases hl
  · subst ‹r = core.result.Result.Ok peaks›
    obtain ⟨peak, opens, hp⟩ := r_post
    simp only [reduceCtorEq, false_iff, not_and]
    rintro _ ⟨l, peak', hl, op, hf⟩
    rw [← o_post, ‹o = some layout›] at hl
    cases hl
    have := op.2.2.2.2.symm.trans opens.2.2.2.2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    rw [this.1, ← hp] at hf
    rw [‹o1 = none›] at o1_post
    simp [alloc.vec.Vec.deref] at o1_post
    rw [hf] at o1_post
    cases o1_post
  · subst ‹r = core.result.Result.Ok peaks›
    obtain ⟨peak, opens, hp⟩ := r_post
    have hfold : Folds law n i location e digests folded :=
      ⟨layout, peak, o_post.symm.trans ‹o = some layout›, opens, by
        rw [← ‹o1 = some folded›, o1_post]; simp [alloc.vec.Vec.deref, hp]⟩
    simp only [core.result.Result.Ok.injEq]
    constructor
    · rintro rfl; exact ⟨by scalar_tac, hfold⟩
    · rintro ⟨_, h⟩; exact folds_unique law hfold h
  · subst ‹r = core.result.Result.Err error›
    simp only [reduceCtorEq, false_iff, not_and]
    rintro _ ⟨l, peak', hl, op, hf⟩
    rw [← o_post, ‹o = some layout›] at hl
    cases hl
    exact r_post peak' op

/-- Production's `root_digest` accepts exactly a location below the leaf count whose proof
`Accepts` describes. -/
theorem root_digest_iff (n : Std.U64) (i : Std.Usize) (location : Std.U64)
    (e : Slice Std.U8) (digests : Slice D) (room : digests.length < Usize.max) :
    element.root_digest H nodes n i location e digests ⦃ r =>
      ∀ root, r = .Ok root ↔
        (location.val < n.val ∧ Accepts law n i location e digests root) ⦄ := by
  unfold element.root_digest
  step*
  all_goals intro root
  · simp only [core.result.Result.Ok.injEq, accepts_iff]
    have hf := (r_post folded).mp ‹_›
    constructor
    · rintro rfl; exact ⟨hf.1, folded, hf.2, t_post⟩
    · rintro ⟨_, g, hg, rfl⟩
      rw [folds_unique law hg hf.2, t_post]
  · subst_vars
    simp only [reduceCtorEq, false_iff, not_and, accepts_iff]
    rintro hlt ⟨g, hg, _⟩
    have := (r_post g).mpr ⟨hlt, hg⟩
    simp_all

/-- Production's `root_digest` accepts only a location below the leaf count, and only as
`Accepts` describes. -/
@[step] theorem root_digest.spec (n : Std.U64) (i : Std.Usize) (location : Std.U64)
    (e : Slice Std.U8) (digests : Slice D) (room : digests.length < Usize.max) :
    element.root_digest H nodes n i location e digests ⦃ r =>
      ∀ root, r = .Ok root → location.val < n.val ∧ Accepts law n i location e digests root ⦄ := by
  obtain ⟨r, hr, hp⟩ := spec_exists (root_digest_iff law n i location e digests room)
  rw [hr]
  simpa using fun root h => (hp root).mp h

end RootDigest

section Extract

variable (law : Lawful H A nodes)

theorem accepts_at {n : Std.U64} {i : Std.Usize} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {root : D} (acc : Accepts law n i location e digests root)
    {l : element.Layout} (hl : layoutF law n i location = some l) :
    ∃ peak folded, Opens law l location e digests peak ∧
      foldPeaksN law (peakListN l digests.val peak) l.to_fold.val = some folded ∧
      root = commitF law n i folded := by
  obtain ⟨l', peak, folded, hl', op, hf, hr⟩ := acc
  rw [hl] at hl'
  cases hl'
  exact ⟨peak, folded, op, hf, hr⟩

theorem opens_unique {l : element.Layout} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {p q : D} (hp : Opens law l location e digests p)
    (hq : Opens law l location e digests q) : p = q := by
  have := hp.2.2.2.2.symm.trans hq.2.2.2.2
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.1

theorem accepts_root {n : Std.U64} {i : Std.Usize} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {root : D} (acc : Accepts law n i location e digests root)
    {l : element.Layout} (hl : layoutF law n i location = some l) (peaks : alloc.vec.Vec D)
    (hpk : ∃ peak, Opens law l location e digests peak ∧
      peaks.val = peakListN l digests.val peak)
    {folded : D} (hf : foldPeaksN law (alloc.vec.Vec.deref peaks).val l.to_fold.val = some folded) :
    root = commitF law n i folded := by
  obtain ⟨peak, folded', op, hf', hr⟩ := accepts_at law acc hl
  obtain ⟨peak', op', hp⟩ := hpk
  have := opens_unique law op op'
  subst this
  have : (alloc.vec.Vec.deref peaks).val = peaks.val := by simp [alloc.vec.Vec.deref]
  rw [this, hp, hf'] at hf
  simp only [Option.some.injEq] at hf
  rw [hr, hf]

theorem accepts_fold {n : Std.U64} {i : Std.Usize} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {root : D} (acc : Accepts law n i location e digests root)
    {l : element.Layout} (hl : layoutF law n i location = some l) (peaks : alloc.vec.Vec D)
    (hpk : ∃ peak, Opens law l location e digests peak ∧
      peaks.val = peakListN l digests.val peak) :
    ∃ folded, foldPeaksN law (alloc.vec.Vec.deref peaks).val l.to_fold.val = some folded := by
  obtain ⟨peak, folded', op, hf', _⟩ := accepts_at law acc hl
  obtain ⟨peak', op', hp⟩ := hpk
  have := opens_unique law op op'
  subst this
  have deref : (alloc.vec.Vec.deref peaks).val = peaks.val := by simp [alloc.vec.Vec.deref]
  exact ⟨folded', by rw [deref, hp, hf']⟩

omit law in
theorem peakListN_at (l : element.Layout) (digests : List D) (peak : D)
    (fits : l.before.val ≤ digests.length) :
    (peakListN l digests peak)[l.before.val]? = some peak := by
  simp [peakListN, List.getElem?_append_right, List.length_take, Nat.min_eq_left fits]

omit law in
theorem peakListN_length (l : element.Layout) (digests : List D) (peak : D)
    (fits : l.before.val + l.after.val ≤ digests.length) :
    (peakListN l digests peak).length = l.before.val + 1 + l.after.val := by
  simp [peakListN, List.length_take, List.length_drop]
  omega

include law

attribute [local step] same.spec

/-- `extract_commit` finds the collision in the commitment to the size for two proofs, at any
locations, that claim different sizes and are accepted with roots of the same bytes. -/
@[step] theorem extract_commit.spec (la : Std.U64) (a : Slice Std.U8) (na : Std.U64)
    (ia : Std.Usize) (da : Slice D) (lb : Std.U64) (b : Slice Std.U8) (nb : Std.U64)
    (ib : Std.Usize) (db : Slice D) (rooma : da.length < Usize.max)
    (roomb : db.length < Usize.max) :
    extract_commit H nodes la a na ia da lb b nb ib db ⦃ r =>
      (na ≠ nb ∨ ia ≠ ib) → ∀ ra rb, Accepts law na ia la a da ra →
        Accepts law nb ib lb b db rb → viewF law ra = viewF law rb →
        ∃ c, r = some c ∧ Collides law a b c ⦄ := by
  unfold extract_commit
  step*
  all_goals try intro differ root_a root_b acca accb same_root
  -- Branches where a proof that `Accepts` would have been rejected.
  all_goals first
    | (exfalso
       obtain ⟨l, _, _, hl, _⟩ := acca
       rw [← o_post, ‹o = none›] at hl
       cases hl)
    | (exfalso
       obtain ⟨l, _, _, hl, _⟩ := accb
       rw [← o1_post, ‹o1 = none›] at hl
       cases hl)
    | (exfalso
       obtain ⟨peak, _, op, _⟩ := accepts_at law acca (o_post.symm.trans ‹o = some layout›)
       rw [‹r = _›] at r_post
       exact r_post peak op)
    | (exfalso
       obtain ⟨peak, _, op, _⟩ := accepts_at law accb (o1_post.symm.trans ‹o1 = some layout1›)
       rw [‹r1 = _›] at r1_post
       exact r1_post peak op)
    | (exfalso
       rw [‹r = _›] at r_post
       obtain ⟨f, hf⟩ := accepts_fold law acca (o_post.symm.trans ‹o = some layout›) peaks r_post
       rw [← o2_post, ‹o2 = none›] at hf
       cases hf)
    | (exfalso
       rw [‹r1 = _›] at r1_post
       obtain ⟨f, hf⟩ := accepts_fold law accb (o1_post.symm.trans ‹o1 = some layout1›) peaks1
         r1_post
       rw [← o3_post, ‹o3 = none›] at hf
       cases hf)
    | skip
  -- The same size: excluded by `differ`.
  all_goals first
    | (exfalso; simp_all; done)
    | skip
  -- Different sizes: the commitments collide.
  all_goals try subst ‹na = nb›
  all_goals
    rw [‹r = _›] at r_post
    rw [‹r1 = _›] at r1_post
    have ra := accepts_root law acca (o_post.symm.trans ‹o = some layout›) peaks r_post
      (o2_post.symm.trans ‹o2 = some folded›)
    have rb := accepts_root law accb (o1_post.symm.trans ‹o1 = some layout1›) peaks1 r1_post
      (o3_post.symm.trans ‹o3 = some folded1›)
    refine ⟨_, rfl, ?_, by rw [← ra, ← rb]; exact same_root⟩
    simp_all

end Extract

end commonware_verification_merkle.formal
