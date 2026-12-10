module

public import CommonwareMerkle.Range

/-! # What `root_folded` and `root_digest` accept

Production's `single_layout` returns, so it is a function `layoutF` of the size and the location;
`root_folded` accepts exactly the proofs that `Folds` describes and `root_digest` those that
`Accepts` describes. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

open environment.extract

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

section Layout

variable (law : Lawful H A nodes)

include law in
/-- `single_layout` returns. -/
theorem single_layout_ok (n : Std.U64) (i : Std.Usize) (l : Std.U64) :
    ∃ o, range.single_layout H nodes n i l = ok o := by
  have key : range.single_layout H nodes n i l ⦃ _ => True ⦄ := by
    unfold range.single_layout
    step*
    obtain ⟨hfl, hle, hin, hb, hne, hmid, hend, hfold, hlist⟩ := o1_post layout ‹_›
    have hlen : peaks.deref.length = peaks.length := by simp [alloc.vec.Vec.deref, Slice.length]
    have h64 : peaks.length ≤ 64 := by scalar_tac
    rw [hlen] at hle hlist
    have hl : peaks.len.val = peaks.length := by simp
    have hf : layout.folded.val ≤ layout.first.val := by
      rw [hfold]; split <;> omega
    have hla : layout.listed_after.val ≤ peaks.length := by
      rw [hlist]; split <;> omega
    clear o1_post hb hne hmid hend b_post o_post
    split
    all_goals step*
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
  obtain ⟨o, ho, -⟩ := spec_exists key
  exact ⟨o, ho⟩

/-- `single_layout` as a pure function. -/
noncomputable def layoutF (n : Std.U64) (i : Std.Usize) (l : Std.U64) : Option element.Layout :=
  Classical.choose (single_layout_ok law n i l)

theorem single_layout_eq (n : Std.U64) (i : Std.Usize) (l : Std.U64) :
    range.single_layout H nodes n i l = ok (layoutF law n i l) :=
  Classical.choose_spec (single_layout_ok law n i l)

theorem layoutF_of {n : Std.U64} {i : Std.Usize} {l : Std.U64} {o : Option element.Layout}
    (h : range.single_layout H nodes n i l = ok o) : layoutF law n i l = o := by
  have := (single_layout_eq law n i l).symm.trans h
  rw [ok.injEq] at this
  exact this

include law in
@[step] theorem single_layout.spec (n : Std.U64) (i : Std.Usize) (l : Std.U64) :
    range.single_layout H nodes n i l ⦃ o => o = layoutF law n i l ⦄ := by
  rw [single_layout_eq law]; simp

end Layout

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

theorem opens_unique {l : element.Layout} {location : Std.U64} {e : Slice Std.U8}
    {digests : Slice D} {p q : D} (hp : Opens law l location e digests p)
    (hq : Opens law l location e digests q) : p = q := by
  have := hp.2.2.2.2.symm.trans hq.2.2.2.2
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.1

end Extract

end commonware_verification_merkle.formal
