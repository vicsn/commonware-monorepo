module

public import CommonwareMerkle.Binding

/-! # Reading through a batch matches applying it

Specs of `storage/src/merkle/overlay.rs` over the vectors of `formal/harness.rs`, and the proof of
the claim `overlay_matches_apply` in `storage/src/merkle/formal/claims.rs`. Checked; nothing here is
trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal.overlay_proof
open claims.terms harness

variable {D : Type} {C : core.marker.Copy D}

/-- The store and record instances of the harness. -/
abbrev PS (C : core.marker.Copy D) := Plain.Insts.Commonware_verification_merkleOverlayStore C
abbrev CR (C : core.marker.Copy D) := Changes.Insts.Commonware_verification_merkleOverlayRecord C

/-! ## The vectors as lists -/

/-- The digest of the first entry at `pos`. -/
def entryF (pos : Std.U64) : List (Std.U64 × D) → Option D
  | [] => none
  | e :: rest => if e.1 = pos then some e.2 else entryF pos rest

@[step] theorem entry.spec (es : Slice (Std.U64 × D)) (pos : Std.U64) (i : Std.Usize) :
    harness.entry C es pos i ⦃ r => r = entryF pos (es.val.drop i.val) ⦄ := by
  unfold harness.entry
  step*
  · have : es.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this, entryF]
  · rw [List.drop_eq_getElem_cons (by scalar_tac), ← i2_post]
    simp_all [entryF]
  · rw [r_post, i3_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), ← i2_post]
    simp_all [entryF]
termination_by es.length - i.val
decreasing_by scalar_decr_tac

/-- The entries with the digest of each entry at `pos` replaced by `d`. -/
def setF (pos : Std.U64) (d : D) (l : List (Std.U64 × D)) : List (Std.U64 × D) :=
  l.map fun e => if e.1 = pos then (pos, d) else e

theorem setF_keys (pos : Std.U64) (d : D) (l : List (Std.U64 × D)) :
    (setF pos d l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [setF, List.map_cons] at ih ⊢
    split <;> simp_all

theorem entryF_setF (pos q : Std.U64) (d : D) (l : List (Std.U64 × D)) :
    entryF q (setF pos d l) = if q = pos ∧ (entryF pos l).isSome then some d else entryF q l := by
  induction l with
  | nil => simp [setF, entryF]
  | cons e rest ih =>
    simp only [setF, List.map_cons] at ih ⊢
    by_cases he : e.1 = pos
    · subst he
      by_cases hq : q = e.1 <;> simp_all [entryF]
    · by_cases hq : e.1 = q
      · subst hq
        simp_all [entryF]
      · simp_all [entryF]

/-- Whether two entry lists have the same positions decides which positions have an entry. -/
theorem entryF_isSome_keys (q : Std.U64) (l m : List (Std.U64 × D))
    (keys : l.map Prod.fst = m.map Prod.fst) : (entryF q l).isSome = (entryF q m).isSome := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [entryF]
  | cons e rest ih =>
    cases m with
    | nil => simp at keys
    | cons f mrest =>
      simp only [List.map_cons, List.cons.injEq] at keys
      obtain ⟨hk, hr⟩ := keys
      simp only [entryF, hk]
      by_cases h : f.1 = q <;> simp [h, ih _ hr]

theorem vec_cast_len {α : Type _} (v : alloc.vec.Vec α) :
    (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len v)).val = v.length := by
  simp [alloc.vec.Vec.len, Slice.len, Slice.length]

theorem vec_cast_usize_val {α : Type _} (v : alloc.vec.Vec α) (x : Std.U64) (lt : x.val < v.length) :
    (UScalar.cast UScalarTy.Usize x).val = x.val :=
  cast_usize_val v.slice x (by simpa [alloc.vec.Vec.length, alloc.vec.Vec.val] using lt)

/-! ## The store -/

/-- The node of `s` at `pos`. -/
def readF (s : Plain D) (pos : Std.U64) : Option D :=
  if pos.val < s.boundary.val then entryF pos s.pinned.val
  else s.nodes.val[pos.val - s.boundary.val]?

/-- Whether `s` has pruned the node at `q` and not pinned it. -/
def dropped (s : Plain D) (q : Std.U64) : Bool :=
  decide (q.val < s.boundary.val) && (entryF q s.pinned.val).isNone

@[step] theorem read.spec (s : Plain D) (pos : Std.U64) :
    overlay.read C (PS C) s pos ⦃ r => r = readF s pos ⦄ := by
  unfold overlay.read
  simp only [PS, Plain.Insts.Commonware_verification_merkleOverlayStore,
    Plain.Insts.Commonware_verification_merkleOverlayStore.boundary,
    Plain.Insts.Commonware_verification_merkleOverlayStore.pinned,
    Plain.Insts.Commonware_verification_merkleOverlayStore.retained]
  have hlen := vec_cast_len s.nodes
  step*
  · have hb : pos.val < s.boundary.val := by scalar_tac
    simp [r_post, readF, alloc.vec.Vec.deref, hb]
  · rw [i2_post, vec_cast_usize_val s.nodes i (by rw [i1_post] at *; scalar_tac)]
    rw [i1_post] at *; scalar_tac
  · have hi : i.val < s.nodes.length := by rw [i1_post] at *; scalar_tac
    have h2 : i2.val = i.val := by rw [i2_post, vec_cast_usize_val s.nodes i hi]
    have hb : ¬ pos.val < s.boundary.val := by scalar_tac
    simp only [readF, hb, ↓reduceIte]
    have : i2.val = pos.val - s.boundary.val := by omega
    simp [t_post, this]
  · have hi : ¬ i.val < s.nodes.length := by rw [i1_post] at *; scalar_tac
    have hb : ¬ pos.val < s.boundary.val := by scalar_tac
    simp only [readF, hb, ↓reduceIte]
    rw [List.getElem?_eq_none (by scalar_tac)]

@[step] theorem set_retained.spec (s : Plain D) (index : Std.U64) (d : D)
    (h : index.val < s.nodes.length) :
    Plain.Insts.Commonware_verification_merkleOverlayStore.set_retained C s index d ⦃ s' =>
      s'.boundary = s.boundary ∧ s'.pinned = s.pinned ∧
        s'.nodes.val = s.nodes.val.set index.val d ⦄ := by
  unfold Plain.Insts.Commonware_verification_merkleOverlayStore.set_retained
  have hc := vec_cast_usize_val s.nodes index h
  step*
  rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, i_post, hc]

theorem setF_drop (pos : Std.U64) (d : D) (l : List (Std.U64 × D)) (i : Nat) (hlt : i < l.length) :
    setF pos d (l.drop i) =
      (if l[i].1 = pos then (pos, d) else l[i]) :: setF pos d (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hlt]; rfl

theorem take_succ_get {α : Type _} (l : List α) (i : Nat) (hlt : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl

@[step] theorem set_pinned_loop.spec (s : Plain D) (pos : Std.U64) (d : D) (i : Std.Usize)
    (hi : i.val ≤ s.pinned.length) :
    Plain.Insts.Commonware_verification_merkleOverlayStore.set_pinned_loop s pos d i ⦃ r =>
      r.1 = s.boundary ∧ r.2.1 = s.nodes ∧
        r.2.2.val = s.pinned.val.take i.val ++ setF pos d (s.pinned.val.drop i.val) ⦄ := by
  unfold Plain.Insts.Commonware_verification_merkleOverlayStore.set_pinned_loop
  step*
  · have hlt : i.val < s.pinned.val.length := by scalar_tac
    have he : (s.pinned.val[i.val]).1 = i2 := by rw [← i2_post]
    split
    · rename_i heq
      step*
      rcases x with ⟨⟨k, z⟩, back⟩
      simp only at x_post x_post1 ⊢
      have hlen' : (back (k, d)).length = s.pinned.length := by
        rw [x_post1]; simp [alloc.vec.Vec.set_val_eq]
      step*
      have hi3 : k = pos := by
        rw [show k = (s.pinned.val[i.val]).1 by rw [← x_post], he, heq]
      have hl : (s.pinned.val.set i.val (pos, d)).length = s.pinned.val.length := by simp
      refine ⟨r_post, r_post1, ?_⟩
      rw [r_post2, x_post1, alloc.vec.Vec.set_val_eq, hi3, i3_post,
        take_succ_get _ _ (by rw [hl]; exact hlt), setF_drop _ _ _ _ hlt]
      simp only [List.take_set_of_le (Nat.le_refl _), List.getElem_set_self,
        List.drop_set_of_lt (Nat.lt_succ_self _), he, heq, ↓reduceIte, List.append_assoc,
        List.singleton_append]
    · rename_i hne
      step*
      refine ⟨r_post, r_post1, ?_⟩
      rw [r_post2, i3_post, take_succ_get _ _ hlt, setF_drop _ _ _ _ hlt]
      simp only [he, hne, ↓reduceIte, List.append_assoc, List.singleton_append]
  · have : s.pinned.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this, List.take_of_length_le this, setF]
termination_by s.pinned.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem set_pinned.spec (s : Plain D) (pos : Std.U64) (d : D) :
    Plain.Insts.Commonware_verification_merkleOverlayStore.set_pinned C s pos d ⦃ s' =>
      s'.boundary = s.boundary ∧ s'.nodes = s.nodes ∧ s'.pinned.val = setF pos d s.pinned.val ⦄ := by
  unfold Plain.Insts.Commonware_verification_merkleOverlayStore.set_pinned
  step*
  simp_all

@[step] theorem append_loop.spec (s : Plain D) (ds : Slice D) (i : Std.Usize)
    (room : s.nodes.length + (ds.length - i.val) ≤ Usize.max) :
    Plain.Insts.Commonware_verification_merkleOverlayStore.append_loop s ds i ⦃ s' =>
      s'.boundary = s.boundary ∧ s'.pinned = s.pinned ∧
        s'.nodes.val = s.nodes.val ++ ds.val.drop i.val ⦄ := by
  unfold Plain.Insts.Commonware_verification_merkleOverlayStore.append_loop
  step*
  · have : v.length = s.nodes.length + 1 := by simp [alloc.vec.Vec.length, v_post]
    simp only [this]; scalar_tac
  · have hlt : i.val < ds.val.length := by scalar_tac
    refine ⟨s'_post, s'_post1, ?_⟩
    rw [s'_post2, v_post, i2_post, List.drop_eq_getElem_cons (i := i.val) hlt, t_post]
    simp
  · have : ds.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by ds.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem overwrite.spec (s : Plain D) (pos : Std.U64) (d : D)
    (h : pos.val < s.boundary.val + s.nodes.length) :
    overlay.overwrite C (PS C) s pos d ⦃ s' =>
      s'.boundary = s.boundary ∧ s'.nodes.length = s.nodes.length ∧
        s'.pinned.val.map Prod.fst = s.pinned.val.map Prod.fst ∧
        ∀ q, readF s' q = if q = pos ∧ dropped s pos = false then some d else readF s q ⦄ := by
  unfold overlay.overwrite
  simp only [PS, Plain.Insts.Commonware_verification_merkleOverlayStore,
    Plain.Insts.Commonware_verification_merkleOverlayStore.boundary]
  step*
  · have hnd : dropped s pos = false := by simp [dropped]; scalar_tac
    refine ⟨s'_post, by simp [alloc.vec.Vec.length, s'_post2], by rw [s'_post1], fun q => ?_⟩
    simp only [readF, s'_post, s'_post1, s'_post2, hnd]
    by_cases hq : q.val < s.boundary.val
    · have : q ≠ pos := by intro e; subst e; scalar_tac
      simp [hq, this]
    · by_cases e : q = pos
      · subst e
        have : i.val < s.nodes.val.length := by simp [alloc.vec.Vec.length] at h; scalar_tac
        simp [hq, List.getElem?_set, i_post, this]
        omega
      · have hne : q.val - s.boundary.val ≠ i.val := by
          intro h'; apply e; apply UScalar.eq_of_val_eq; scalar_tac
        simp [hq, e, List.getElem?_set_ne (Ne.symm hne)]
  · have hpos : pos.val < s.boundary.val := by scalar_tac
    refine ⟨s'_post, by rw [s'_post1], by rw [s'_post2, setF_keys], fun q => ?_⟩
    simp only [readF, s'_post, s'_post1, s'_post2]
    by_cases hq : q.val < s.boundary.val
    · simp only [hq, ↓reduceIte, entryF_setF]
      cases hp : entryF pos s.pinned.val <;> simp [dropped, hpos, hp]
    · have : q ≠ pos := by intro e; subst e; exact hq hpos
      simp [hq, this]

/-! ## The records -/

/-- Number of nodes after `r`'s changes. -/
def sizeN (r : Changes D) : Nat := r.parent_size.val + r.appended.length

/-- What `r` says about the node at `pos`, as `find` returns it. -/
def findF (r : Changes D) (pos : Std.U64) : Option (Option D) :=
  if r.parent_size.val ≤ pos.val then some r.appended.val[pos.val - r.parent_size.val]?
  else (entryF pos r.overwrites.val).map some

/-- What the records `l`, oldest first, say about the node at `pos`, the newest first. -/
def viewL (pos : Std.U64) : List (Changes D) → Option (Option D)
  | [] => none
  | r :: rest => (viewL pos rest).or (findF r pos)

theorem viewL_append (pos : Std.U64) (l m : List (Changes D)) :
    viewL pos (l ++ m) = (viewL pos m).or (viewL pos l) := by
  induction l with
  | nil => simp [viewL]
  | cons r rest ih => simp [viewL, ih, Option.or_assoc]

theorem viewL_single (pos : Std.U64) (r : Changes D) : viewL pos [r] = findF r pos := by
  simp [viewL]

@[step] theorem find.spec (r : Changes D) (pos : Std.U64) :
    overlay.find C (CR C) r pos ⦃ x => x = findF r pos ⦄ := by
  unfold overlay.find
  simp only [CR, Changes.Insts.Commonware_verification_merkleOverlayRecord,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.parent_size,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.appended,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.overwritten]
  have hd : r.appended.deref.val = r.appended.val := by simp [alloc.vec.Vec.deref]
  have hdo : r.overwrites.deref.val = r.overwrites.val := by simp [alloc.vec.Vec.deref]
  have hl := cast_len_u64 r.appended.deref
  step*
  · have hlt : index.val < r.appended.deref.length := by rw [i1_post] at *; scalar_tac
    rw [i2_post, cast_usize_val r.appended.deref index hlt]; exact hlt
  · have hlt : index.val < r.appended.deref.length := by rw [i1_post] at *; scalar_tac
    have h2 : i2.val = pos.val - r.parent_size.val := by
      rw [i2_post, cast_usize_val _ _ hlt, index_post]
    have hp : r.parent_size.val ≤ pos.val := by scalar_tac
    simp only [findF, hp, ↓reduceIte, t_post]
    simp [h2, hd]
  · have hp : r.parent_size.val ≤ pos.val := by scalar_tac
    have hge : ¬ index.val < r.appended.deref.length := by rw [i1_post] at *; scalar_tac
    simp only [findF, hp, ↓reduceIte]
    simp [List.getElem?_eq_none, hd]
    scalar_tac
  · simp only [findF, show ¬ r.parent_size.val ≤ pos.val by scalar_tac, ↓reduceIte]
    simp_all
  · simp only [findF, show ¬ r.parent_size.val ≤ pos.val by scalar_tac, ↓reduceIte]
    simp_all
    exact ⟨_, o_post.symm, o_post⟩

@[step] theorem size.spec (r : Changes D) (h : sizeN r ≤ U64.max) :
    overlay.size C (CR C) r ⦃ n => n.val = sizeN r ⦄ := by
  unfold overlay.size
  simp only [CR, Changes.Insts.Commonware_verification_merkleOverlayRecord,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.parent_size,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.appended]
  have hl := cast_len_u64 r.appended.deref
  have hd : r.appended.deref.length = r.appended.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.length]
  step*
  · have : i2.val = r.appended.length := by rw [i2_post, hl, hd]
    simp only [sizeN] at h; omega
  · have : i2.val = r.appended.length := by rw [i2_post, hl, hd]
    simp only [sizeN]; omega

@[step] theorem resolve_loop.spec (anc : Slice (Changes D)) (pos : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ anc.length) :
    overlay.resolve_loop C (CR C) anc pos i ⦃ x => x = (viewL pos (anc.val.take i.val)).join ⦄ := by
  unfold overlay.resolve_loop
  step*
  · have hlt : i1.val < anc.val.length := by scalar_tac
    rw [show i.val = i1.val + 1 by omega, take_succ_get _ _ hlt, viewL_append, viewL_single,
      ← t_post, ← o_post, ‹o = none›]
    simp [x_post]
  · have hlt : i1.val < anc.val.length := by scalar_tac
    rw [show i.val = i1.val + 1 by omega, take_succ_get _ _ hlt, viewL_append, viewL_single,
      ← t_post, ← o_post, ‹o = some found›]
    simp
  · have : i.val = 0 := by scalar_tac
    simp [this, viewL]
termination_by i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem resolve.spec (tip : Changes D) (anc : Slice (Changes D)) (pos : Std.U64)
    (h : sizeN tip ≤ U64.max) :
    overlay.resolve C (CR C) tip anc pos ⦃ x =>
      x = if sizeN tip ≤ pos.val then none else ((findF tip pos).or (viewL pos anc.val)).join ⦄ := by
  unfold overlay.resolve
  step*
  · have hp : ¬ sizeN tip ≤ pos.val := by scalar_tac
    simp only [hp, ↓reduceIte, x_post, ← o_post, ‹o = none›, Slice.len_val, List.take_length]
    simp
  · have hp : ¬ sizeN tip ≤ pos.val := by scalar_tac
    simp only [hp, ↓reduceIte, ← o_post, ‹o = some found›]
    simp

/-! ## Replaying the records -/

theorem entryF_none_of_not_mem (q : Std.U64) (l : List (Std.U64 × D)) (h : q ∉ l.map Prod.fst) :
    entryF q l = none := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [entryF, Ne.symm h.1, ih h.2]

/-- `dropped` depends only on the boundary and the positions pinned. -/
theorem dropped_keys (s t : Plain D) (hb : t.boundary = s.boundary)
    (hk : t.pinned.val.map Prod.fst = s.pinned.val.map Prod.fst) (q : Std.U64) :
    dropped t q = dropped s q := by
  have := entryF_isSome_keys q _ _ hk
  simp only [dropped, hb]
  cases h1 : entryF q t.pinned.val <;> cases h2 : entryF q s.pinned.val <;> simp_all

/-- A dropped node reads as nothing. -/
theorem readF_dropped (s : Plain D) (q : Std.U64) (h : dropped s q = true) : readF s q = none := by
  simp only [dropped, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  simp [readF, h.1, h.2]

@[step] theorem write_overwrites_loop.spec (r : Changes D) (s : Plain D) (i : Std.Usize)
    (keys : ∀ e ∈ r.overwrites.val.drop i.val, e.1.val < s.boundary.val + s.nodes.length)
    (nodup : ((r.overwrites.val.drop i.val).map Prod.fst).Nodup) :
    Changes.Insts.Commonware_verification_merkleOverlayRecord.write_overwrites_loop C (PS C) r s i
      ⦃ s' => s'.boundary = s.boundary ∧ s'.nodes.length = s.nodes.length ∧
        s'.pinned.val.map Prod.fst = s.pinned.val.map Prod.fst ∧
        ∀ q, readF s' q = match entryF q (r.overwrites.val.drop i.val) with
          | some d => if dropped s q then readF s q else some d
          | none => readF s q ⦄ := by
  unfold Changes.Insts.Commonware_verification_merkleOverlayRecord.write_overwrites_loop
  step*
  · have hlt : i.val < r.overwrites.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    rw [← pos_post] at hd
    exact keys (pos, digest) (by rw [hd]; simp)
  · have hlt : i.val < r.overwrites.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    rw [← pos_post] at hd
    intro e he
    rw [store1_post, store1_post1]
    apply keys
    rw [hd]
    rw [i2_post] at he
    exact List.mem_cons_of_mem _ he
  · have hlt : i.val < r.overwrites.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    rw [← pos_post] at hd
    rw [hd] at nodup
    rw [i2_post]
    exact (List.nodup_cons.mp (by simpa using nodup)).2
  · have hlt : i.val < r.overwrites.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    rw [← pos_post] at hd
    rw [hd] at nodup
    simp only [List.map_cons, List.nodup_cons] at nodup
    refine ⟨by rw [s'_post, store1_post], by rw [s'_post1, store1_post1],
      by rw [s'_post2, store1_post2], fun q => ?_⟩
    have hdq := dropped_keys s store1 store1_post store1_post2 q
    simp only [i2_post] at s'_post3
    rw [s'_post3 q, hdq, hd]
    simp only [entryF]
    by_cases hq : pos = q
    · subst hq
      have hn : entryF pos (List.drop (i.val + 1) r.overwrites.val) = none :=
        entryF_none_of_not_mem _ _ nodup.1
      rw [hn, store1_post3 pos]
      cases dropped s pos <;> simp
    · rw [store1_post3 q]
      have : ¬ (q = pos ∧ dropped s pos = false) := fun h => hq h.1.symm
      simp only [hq, this, ↓reduceIte]
  · have : r.overwrites.val.length ≤ i.val := by scalar_tac
    intro q
    simp [List.drop_of_length_le this, entryF]
termination_by r.overwrites.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- A record as production's are: its size fits in a `u64`, and it overwrites distinct positions
below the size before it. -/
def WF (r : Changes D) : Prop :=
  sizeN r ≤ U64.max ∧ (r.overwrites.val.map Prod.fst).Nodup ∧
    ∀ e ∈ r.overwrites.val, e.1.val < r.parent_size.val

/-- Number of nodes of `s`. -/
def sizeS (s : Plain D) : Nat := s.boundary.val + s.nodes.length

/-- Reading after appending `app` to `t`'s nodes. -/
theorem readF_append (t s' : Plain D) (app : List D) (hb : s'.boundary = t.boundary)
    (hp : s'.pinned = t.pinned) (hn : s'.nodes.val = t.nodes.val ++ app) (q : Std.U64) :
    readF s' q = if q.val < sizeS t then readF t q else app[q.val - sizeS t]? := by
  simp only [readF, sizeS, hb, hp, hn]
  by_cases h1 : q.val < t.boundary.val
  · simp [h1]; intro; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : q.val < t.boundary.val + t.nodes.length
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [alloc.vec.Vec.length] at h2 ⊢; omega)]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp [alloc.vec.Vec.length] at h2 ⊢; omega)]
      congr 1
      simp [alloc.vec.Vec.length]; omega

@[step] theorem apply.spec (s : Plain D) (r : Changes D) (wf : WF r)
    (hsize : sizeS s = r.parent_size.val) (room : sizeN r - s.boundary.val ≤ Usize.max) :
    overlay.apply C (CR C) (PS C) s r ⦃ s' =>
      s'.boundary = s.boundary ∧ sizeS s' = sizeN r ∧
        s'.pinned.val.map Prod.fst = s.pinned.val.map Prod.fst ∧
        ∀ q, readF s' q = if dropped s q then readF s q else
          match findF r q with
          | some f => f
          | none => readF s q ⦄ := by
  unfold overlay.apply
  simp only [CR, PS, Changes.Insts.Commonware_verification_merkleOverlayRecord,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.write_overwrites,
    Changes.Insts.Commonware_verification_merkleOverlayRecord.appended,
    Plain.Insts.Commonware_verification_merkleOverlayStore,
    Plain.Insts.Commonware_verification_merkleOverlayStore.append]
  obtain ⟨hfits, nodup, keys⟩ := wf
  have hd : r.appended.deref.val = r.appended.val := by simp [alloc.vec.Vec.deref]
  have hdl : r.appended.deref.length = r.appended.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.length]
  simp only [sizeS, sizeN, alloc.vec.Vec.length] at hsize room hfits hdl
  step*
  · intro e he
    simp at he
    have := keys e he
    simp only [alloc.vec.Vec.length]
    omega
  · simpa using nodup
  · simp only [alloc.vec.Vec.length] at store1_post1 ⊢
    rw [store1_post1, hdl]; simp; omega
  · simp only [List.drop_zero, hd] at s'_post2 store1_post3
    refine ⟨by rw [s'_post, store1_post], ?_, by rw [s'_post1, store1_post2], fun q => ?_⟩
    · simp only [sizeS, sizeN, alloc.vec.Vec.length, s'_post2, s'_post, store1_post,
        List.length_append]
      simp only [alloc.vec.Vec.length] at store1_post1 ⊢
      omega
    · rw [readF_append store1 s' r.appended.val s'_post s'_post1 s'_post2 q]
      have hs1 : sizeS store1 = r.parent_size.val := by
        simp only [sizeS, store1_post, store1_post1]; exact hsize
      rw [hs1]
      by_cases hq : q.val < r.parent_size.val
      · simp only [hq, ↓reduceIte, store1_post3 q, findF,
          show ¬ r.parent_size.val ≤ q.val by omega]
        cases entryF q r.overwrites.val <;> cases dropped s q <;> simp
      · have hnd : dropped s q = false := by
          simp only [dropped, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
        simp only [hq, ↓reduceIte, hnd, findF, show r.parent_size.val ≤ q.val by omega]
        simp

/-- The records `l`, oldest first, are well formed and each begins at the size the one before it
ends at. -/
def Chain : List (Changes D) → Prop
  | [] => True
  | [r] => WF r
  | r :: r' :: rest => WF r ∧ r'.parent_size.val = sizeN r ∧ Chain (r' :: rest)

theorem chain_head (r : Changes D) (l : List (Changes D)) (h : Chain (r :: l)) : WF r := by
  cases l with
  | nil => exact h
  | cons _ _ => exact h.1

theorem chain_tail (r : Changes D) (l : List (Changes D)) (h : Chain (r :: l)) : Chain l := by
  cases l with
  | nil => trivial
  | cons _ _ => exact h.2.2

theorem chain_next (r : Changes D) (l : List (Changes D)) (tip : Changes D)
    (h : Chain (r :: (l ++ [tip]))) : (l.headD tip).parent_size.val = sizeN r := by
  cases l with
  | nil => exact h.2.1
  | cons _ _ => exact h.2.1

theorem chain_last (l : List (Changes D)) (tip : Changes D) (h : Chain (l ++ [tip])) : WF tip := by
  induction l with
  | nil => exact h
  | cons r rest ih => exact ih (chain_tail r _ h)

theorem chain_mono (l : List (Changes D)) (r tip : Changes D) (h : Chain (r :: (l ++ [tip]))) :
    sizeN r ≤ tip.parent_size.val := by
  induction l generalizing r with
  | nil => exact Nat.le_of_eq h.2.1.symm
  | cons a rest ih =>
    have h1 : a.parent_size.val = sizeN r := h.2.1
    have h2 := ih a h.2.2
    simp only [sizeN] at h2 ⊢ h1
    omega

@[step] theorem replay_loop.spec (s : Plain D) (anc : Slice (Changes D)) (tip : Changes D)
    (i : Std.Usize) (chain : Chain (anc.val.drop i.val ++ [tip]))
    (hsize : sizeS s = ((anc.val.drop i.val).headD tip).parent_size.val)
    (room : sizeN tip - s.boundary.val ≤ Usize.max) :
    overlay.replay_loop C (CR C) (PS C) s anc i ⦃ s' =>
      s'.boundary = s.boundary ∧ sizeS s' = tip.parent_size.val ∧
        s'.pinned.val.map Prod.fst = s.pinned.val.map Prod.fst ∧
        ∀ q, readF s' q = if dropped s q then readF s q else
          match viewL q (anc.val.drop i.val) with
          | some f => f
          | none => readF s q ⦄ := by
  unfold overlay.replay_loop
  simp only []
  split
  · have hlt : i.val < anc.val.length := by scalar_tac
    have hd : anc.val.drop i.val = anc.val[i.val] :: anc.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd] at chain hsize
    have wf := chain_head _ _ chain
    have hmono := chain_mono _ _ _ chain
    have hnext := chain_next _ _ _ chain
    have chain' := chain_tail _ _ chain
    have hps : sizeS s = anc.val[i.val].parent_size.val := hsize
    have hroom : sizeN anc.val[i.val] - s.boundary.val ≤ Usize.max := by
      simp only [sizeN] at hmono room ⊢; omega
    step as ⟨t, t_post⟩
    rw [← t_post] at wf hnext hps hroom hmono
    step with apply.spec s t wf hps hroom as ⟨s1, h1, h2, h3, h4⟩
    step as ⟨i2, i2_post⟩
    have hs1 : sizeS s1 = ((anc.val.drop i2.val).headD tip).parent_size.val := by
      rw [i2_post, hnext, h2]
    have chain2 : Chain (anc.val.drop i2.val ++ [tip]) := by rw [i2_post]; exact chain'
    have hroom2 : sizeN tip - s1.boundary.val ≤ Usize.max := by rw [h1]; exact room
    step with replay_loop.spec s1 anc tip i2 chain2 hs1 hroom2 as ⟨s', g1, g2, g3, g4⟩
    refine ⟨by rw [g1, h1], g2, by rw [g3, h3], fun q => ?_⟩
    rw [g4 q, dropped_keys s s1 h1 h3 q, hd, i2_post]
    simp only [viewL]
    by_cases hq : dropped s q = true
    · simp only [hq, ↓reduceIte, h4 q]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, h4 q, ← t_post]
      cases viewL q (List.drop (i.val + 1) anc.val) <;> simp
  · have : anc.val.length ≤ i.val := by scalar_tac
    simp only [List.drop_of_length_le this, List.headD_nil] at hsize
    rw [List.drop_of_length_le this, Std.WP.spec_ok]
    exact ⟨rfl, hsize, rfl, fun q => by simp only [viewL]; split <;> rfl⟩
termination_by anc.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem replay.spec (s : Plain D) (anc : Slice (Changes D)) (start : Std.Usize)
    (tip : Changes D) (chain : Chain (anc.val.drop start.val ++ [tip]))
    (hsize : sizeS s = ((anc.val.drop start.val).headD tip).parent_size.val)
    (room : sizeN tip - s.boundary.val ≤ Usize.max) :
    overlay.replay C (CR C) (PS C) s anc start tip ⦃ s' =>
      s'.boundary = s.boundary ∧
        ∀ q, readF s' q = if dropped s q then readF s q else
          match (findF tip q).or (viewL q (anc.val.drop start.val)) with
          | some f => f
          | none => readF s q ⦄ := by
  unfold overlay.replay
  step with replay_loop.spec s anc tip start chain hsize room as ⟨s1, h1, h2, h3, h4⟩
  step with apply.spec s1 tip (chain_last _ _ chain) h2 (by rw [h1]; exact room)
    as ⟨s', g1, g2, g3, g4⟩
  refine ⟨by rw [g1, h1], fun q => ?_⟩
  rw [g4 q, dropped_keys s s1 h1 h3 q, h4 q]
  by_cases hq : dropped s q = true
  · simp [hq]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    cases findF tip q <;> cases viewL q (List.drop start.val anc.val) <;> simp

/-! ## The terms of the claim -/

@[step] theorem occurs.spec (es : Slice (Std.U64 × D)) (pos : Std.U64) (i : Std.Usize) :
    occurs es pos i ⦃ b => (b = true ↔ pos ∈ (es.val.drop i.val).map Prod.fst) ⦄ := by
  unfold occurs
  step*
  · have : es.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
  · have hlt : i.val < es.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt, ← i2_post]
    simp [‹i2 = pos›]
  · have hlt : i.val < es.val.length := by scalar_tac
    rw [b_post, i3_post, List.drop_eq_getElem_cons (i := i.val) hlt, ← i2_post]
    simp only [List.map_cons, List.mem_cons]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd h.symm ‹_›
      · exact h
termination_by es.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem below_distinct.spec (es : Slice (Std.U64 × D)) (bound : Std.U64) (i : Std.Usize) :
    below_distinct es bound i ⦃ b => (b = true ↔ (((es.val.drop i.val).map Prod.fst).Nodup ∧
      ∀ e ∈ es.val.drop i.val, e.1.val < bound.val)) ⦄ := by
  unfold below_distinct
  step*
  · have : es.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
  · have hlt : i.val < es.val.length := by scalar_tac
    have hb : bound.val ≤ i2.val := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt, ← i2_post]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ h
    have := h _ List.mem_cons_self
    simp at this; omega
  · have hlt : i.val < es.val.length := by scalar_tac
    rw [i3_post] at b_post
    rw [List.drop_eq_getElem_cons hlt, ← i2_post]
    simp only [Bool.false_eq_true, false_iff, not_and, List.map_cons, List.nodup_cons]
    intro h; exact absurd (b_post.mp ‹_›) h.1
  · have hlt : i.val < es.val.length := by scalar_tac
    have hb : i2.val < bound.val := by scalar_tac
    have hocc := ‹_ = true ↔ i2 ∈ List.map Prod.fst (List.drop i3.val es.val)›
    have hnot := ‹¬ _ = true›
    have hn : i2 ∉ List.map Prod.fst (List.drop (i.val + 1) es.val) := by
      rw [← i3_post]; exact fun h => hnot (hocc.mpr h)
    rw [i3_post] at b_post
    rw [b_post, List.drop_eq_getElem_cons (i := i.val) hlt, ← i2_post]
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    simp only [List.map_drop] at hn
    simp [hn, hb]
termination_by es.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem well_formed.spec (r : Changes D) : well_formed r ⦃ b => (b = true ↔ WF r) ⦄ := by
  unfold well_formed
  have hl := vec_cast_len r.appended
  have hdo : r.overwrites.deref.val = r.overwrites.val := by simp [alloc.vec.Vec.deref]
  step*
  · have hps : r.parent_size.val ≤ U64.max := by scalar_tac
    have hmax : (core.num.U64.MAX).val = U64.rMax := by simp [core.num.U64.MAX]
    rw [hmax]; simp only [U64.max_eq, U64.rMax] at *; omega
  · rw [b_post, hdo]
    simp only [WF, sizeN, List.drop_zero]
    have : i1.val = r.appended.length := by rw [i1_post]; exact hl
    have : r.parent_size.val + r.appended.length ≤ U64.max := by
      simp only [U64.max_eq, U64.rMax] at *; scalar_tac
    simp [this]
  · have : i1.val = r.appended.length := by rw [i1_post]; exact hl
    simp only [Bool.false_eq_true, false_iff, WF, sizeN, not_and]
    intro h; simp only [U64.max_eq, U64.rMax] at *; scalar_tac

theorem chain_cons (r tip : Changes D) (l : List (Changes D)) (wf : WF r)
    (next : (l.headD tip).parent_size.val = sizeN r) (h : Chain (l ++ [tip])) :
    Chain (r :: (l ++ [tip])) := by
  cases l with
  | nil => exact ⟨wf, next, h⟩
  | cons a rest => exact ⟨wf, next, h⟩

@[step] theorem chained.spec (anc : Slice (Changes D)) (tip : Changes D) (i : Std.Usize) :
    chained anc tip i ⦃ b => b = true → Chain (anc.val.drop i.val ++ [tip]) ⦄ := by
  unfold chained
  step*
  · have : anc.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le this]
    exact b_post.mp b_post1
  · have hlt : i.val < anc.val.length := by scalar_tac
    have wf := b_post.mp ‹b = true›
    have hd := List.drop_eq_getElem_cons hlt
    rw [← record_post] at hd
    have hfits := wf.1
    have hl := vec_cast_len record.appended
    simp only [sizeN, alloc.vec.Vec.length] at hfits hl
    split
    · have hlt2 : i2.val < anc.val.length := by scalar_tac
      step*
      have hc := b_post b_post1
      rw [hd]
      apply chain_cons _ _ _ wf _ (by rw [i2_post] at hc; exact hc)
      rw [List.drop_eq_getElem_cons (show i.val + 1 < anc.val.length by omega)]
      simp only [List.headD_cons]
      have : (↑anc : List (Changes D))[i.val + 1] = x := by rw [x_post]; simp [i2_post]
      rw [this, ‹x.parent_size = i6›, i6_post, i5_post, hl]; rfl
    · have hge : anc.val.length ≤ i2.val := by scalar_tac
      step*
      have hc := b_post b_post1
      rw [hd]
      apply chain_cons _ _ _ wf _ (by rw [i2_post] at hc; exact hc)
      rw [List.drop_of_length_le (show anc.val.length ≤ i.val + 1 by omega)]
      simp only [List.headD_nil]
      rw [‹tip.parent_size = i6›, i6_post, i5_post, hl]; rfl
termination_by anc.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem usize_max_cast : (UScalar.cast UScalarTy.U64 core.num.Usize.MAX).val = Usize.max := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : Usize.max ≤ U64.max := by
    simp only [Usize.max_def, U64.max_eq]
    have : Usize.numBits ≤ 64 := by simp [Usize.numBits_def]
    have : 2 ^ Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) this
    omega
  simp [core.num.Usize.MAX, U64.max_eq] at *
  omega

@[step] theorem at_record.spec (s : Plain D) (anc : Slice (Changes D)) (tip : Changes D)
    (start : Std.Usize) (wf : sizeN tip ≤ U64.max) :
    at_record s anc tip start ⦃ b => b = true →
      start.val ≤ anc.length ∧
        sizeS s = ((anc.val.drop start.val).headD tip).parent_size.val ∧
        s.boundary.val ≤ sizeN tip ∧ sizeN tip - s.boundary.val < Usize.max ⦄ := by
  unfold at_record
  have hl := vec_cast_len s.nodes
  have hlt := vec_cast_len tip.appended
  have hm := usize_max_cast
  simp only [sizeN, alloc.vec.Vec.length] at wf hl hlt
  have hmax : (core.num.U64.MAX).val = U64.rMax := by simp [core.num.U64.MAX]
  step*
  · have : s.boundary.val ≤ U64.max := by scalar_tac
    rw [hmax]; simp only [U64.max_eq, U64.rMax] at *; omega
  · have hfit : s.boundary.val + s.nodes.val.length ≤ U64.max := by
      rw [i2_post] at *; simp only [U64.max_eq, U64.rMax] at *; scalar_tac
    have hstart : start.val ≤ anc.val.length := by scalar_tac
    split
    · have hlt' : start.val < anc.val.length := by scalar_tac
      have hd := List.drop_eq_getElem_cons hlt'
      step*
      intro hb
      refine ⟨hstart, ?_, ?_, ?_⟩
      · rw [hd]; simp only [List.headD_cons, sizeS, alloc.vec.Vec.length]
        rw [← x_post]; scalar_tac
      · simp only [sizeN, alloc.vec.Vec.length]; scalar_tac
      · simp only [sizeN, alloc.vec.Vec.length]; simp at hb; scalar_tac
    · have hge : anc.val.length ≤ start.val := by scalar_tac
      step*
      intro hb
      refine ⟨hstart, ?_, ?_, ?_⟩
      · rw [List.drop_of_length_le hge]; simp only [List.headD_nil, sizeS, alloc.vec.Vec.length]
        scalar_tac
      · simp only [sizeN, alloc.vec.Vec.length]; scalar_tac
      · simp only [sizeN, alloc.vec.Vec.length]; simp at hb; scalar_tac

theorem chain_all (l : List (Changes D)) (tip : Changes D) (h : Chain (l ++ [tip])) :
    ∀ r ∈ l, WF r := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact chain_head _ _ h
    · exact ih (chain_tail _ _ h) r hr

theorem chain_drop (l : List (Changes D)) (tip : Changes D) (h : Chain (l ++ [tip])) (k : Nat) :
    Chain (l.drop k ++ [tip]) := by
  induction k generalizing l with
  | zero => simpa using h
  | succ k ih =>
    cases l with
    | nil => simpa using h
    | cons a rest => simpa using ih rest (chain_tail _ _ h)

theorem chain_first_le (l : List (Changes D)) (tip : Changes D) (h : Chain (l ++ [tip])) :
    (l.headD tip).parent_size.val ≤ tip.parent_size.val := by
  cases l with
  | nil => simp
  | cons r rest =>
    have := chain_mono rest r tip h
    simp only [List.headD_cons]
    simp only [sizeN] at this; omega

theorem viewL_cons_none (pos : Std.U64) (h : Changes D) (t : List (Changes D))
    (hv : viewL pos (h :: t) = none) : findF h pos = none := by
  simp only [viewL, Option.or_eq_none_iff] at hv
  exact hv.2

theorem findF_some_of_le (pos : Std.U64) (r : Changes D) (h : r.parent_size.val ≤ pos.val) :
    findF r pos ≠ none := by
  simp [findF, h]

/-- In a chain, a node below the last record's end is never read as past an end. -/
theorem viewL_ne_some_none (pos : Std.U64) (l : List (Changes D)) (tip : Changes D)
    (h : Chain (l ++ [tip])) (lt : pos.val < sizeN tip) : viewL pos (l ++ [tip]) ≠ some none := by
  induction l with
  | nil =>
    simp only [List.nil_append, viewL_single, findF]
    split
    · simp only [ne_eq, Option.some.injEq]
      rw [List.getElem?_eq_getElem (by simp only [sizeN, alloc.vec.Vec.length] at lt; omega)]
      simp
    · cases entryF pos tip.overwrites.val <;> simp
  | cons r rest ih =>
    have ih' := ih (chain_tail _ _ h)
    simp only [List.cons_append, viewL]
    cases hv : viewL pos (rest ++ [tip]) with
    | some x =>
      simp only [Option.some_or, ne_eq]
      rw [hv] at ih'; exact ih'
    | none =>
      simp only [Option.none_or, ne_eq]
      intro hf
      have hnext := chain_next r rest tip h
      have hge : sizeN r ≤ pos.val := by
        simp only [findF] at hf
        split at hf
        · simp only [Option.some.injEq, List.getElem?_eq_none_iff] at hf
          simp only [sizeN, alloc.vec.Vec.length]; omega
        · cases entryF pos r.overwrites.val <;> simp at hf
      cases rest with
      | nil =>
        simp only [List.nil_append, viewL_single] at hv
        exact findF_some_of_le pos tip (by simp only [List.headD_nil] at hnext; omega) hv
      | cons a rest' =>
        simp only [List.cons_append] at hv
        exact findF_some_of_le pos a (by simp only [List.headD_cons] at hnext; omega)
          (viewL_cons_none pos a _ hv)

section Bytes

variable {A : core.convert.AsRef D (Slice Std.U8)} (hA : ∀ d, ∃ s, A.as_ref d = ok s)
include hA

/-- The bytes of a digest, for an `as_ref` that returns. -/
noncomputable def viewO (d : D) : Slice Std.U8 := Classical.choose (hA d)

theorem viewO_eq (d : D) : A.as_ref d = ok (viewO hA d) := Classical.choose_spec (hA d)

theorem same_view_eq (a b : D) : same A a b = ok (decide (viewO hA a = viewO hA b)) := by
  obtain ⟨r, hr, hp⟩ := spec_exists (bytes_eq.spec (viewO hA a) (viewO hA b))
  unfold same
  rw [viewO_eq hA a, viewO_eq hA b]
  simp only [bind_ok, hr]
  cases r <;> simp_all

theorem same_node_view (a b : Option D) :
    same_node A a b ⦃ r => (r = true ↔ a.map (viewO hA) = b.map (viewO hA)) ⦄ := by
  unfold same_node
  cases a <;> cases b <;> simp [same_view_eq hA]

theorem holds_applied_view (s : Plain D) (anc : Slice (Changes D)) (start : Std.Usize)
    (pos : Std.U64) (hstart : start.val ≤ anc.length) (wf : ∀ r ∈ anc.val, WF r) :
    holds_applied C A s anc start pos ⦃ b => b = true → ∀ w,
      viewL pos (anc.val.take start.val) = some (some w) →
        (∃ h, readF s pos = some h ∧ viewO hA h = viewO hA w) ∨
          (readF s pos = none ∧ pos.val < s.boundary.val) ⦄ := by
  unfold holds_applied
  simp only [same_view_eq hA]
  split
  · simp_all [viewL]
  · have hpos : 0 < start.val := by scalar_tac
    have hlen : start.val ≤ anc.val.length := by scalar_tac
    step*
    all_goals
      have hilt : i.val < anc.val.length := by omega
      have hmem : c ∈ anc.val := by rw [c_post]; exact List.getElem_mem _
    · exact (wf c hmem).1
    all_goals
      have htake : anc.val.take start.val = anc.val.take i.val ++ [c] := by
        rw [c_post, show start.val = i.val + 1 by omega]; exact take_succ_get _ _ hilt
      have hs : s.val = anc.val.take i.val := by
        rw [s_post]; simp [List.slice]
      have hO : viewL pos (anc.val.take start.val) = (findF c pos).or (viewL pos s.val) := by
        rw [htake, viewL_append, viewL_single, hs]
      have key : ∀ w, viewL pos (anc.val.take start.val) = some (some w) → o = some w := by
        intro w hw
        rw [hO] at hw
        rw [o_post]
        split
        · rename_i hle
          have : findF c pos = some none := by
            have hps : c.parent_size.val ≤ pos.val := by simp only [sizeN] at hle; omega
            simp only [findF, hps, ↓reduceIte, Option.some.injEq]
            apply List.getElem?_eq_none
            simp only [sizeN, alloc.vec.Vec.length] at hle; omega
          rw [this] at hw; simp at hw
        · rw [hw]; rfl
    · intro _ w hw
      have := key w hw
      rw [‹o = none›] at this; cases this
    · intro hd w hw
      have := key w hw
      rw [‹o = some written›] at this
      cases this
      left
      exact ⟨held, by rw [← o1_post, ‹o1 = some held›], by simpa using hd⟩


theorem overlay_matches_apply_true (store : Plain D) (anc : Slice (Changes D)) (tip : Changes D)
    (start : Std.Usize) (pos : Std.U64) :
    claims.overlay_matches_apply C A store anc tip start pos ⦃ r => r = true ⦄ := by
  unfold claims.overlay_matches_apply same_node
  simp only [same_view_eq hA]
  step with chained.spec anc tip 0#usize as ⟨b, hb⟩
  split
  · have chain : Chain (anc.val ++ [tip]) := by simpa using hb ‹_›
    have wftip := chain_last _ _ chain
    step with at_record.spec store anc tip start wftip.1 as ⟨b1, hb1⟩
    split
    · obtain ⟨hstart, hsize, hbt, hroom⟩ := hb1 ‹_›
      have wfall := chain_all _ _ chain
      step with holds_applied_view hA store anc start pos hstart wfall as ⟨b2, hb2⟩
      split
      · have hh := hb2 ‹_›
        have chainD := chain_drop _ _ chain start.val
        have hfirst := chain_first_le _ _ chainD
        step with read.spec store pos as ⟨base, base_post⟩
        step with resolve.spec tip anc pos wftip.1 as ⟨o, o_post⟩
        -- What the records say about the node at pos.
        have hanc : viewL pos anc.val =
            (viewL pos (anc.val.drop start.val)).or (viewL pos (anc.val.take start.val)) := by
          conv_lhs => rw [← List.take_append_drop start.val anc.val]
          rw [viewL_append]
        have hL : viewL pos (anc.val.drop start.val ++ [tip]) =
            (findF tip pos).or (viewL pos (anc.val.drop start.val)) := by
          rw [viewL_append, viewL_single]
        have hTle : sizeN tip ≤ pos.val → findF tip pos = some none := by
          intro hle
          have hps : tip.parent_size.val ≤ pos.val := by simp only [sizeN] at hle; omega
          simp only [findF, hps, ↓reduceIte, Option.some.injEq]
          apply List.getElem?_eq_none
          simp only [sizeN, alloc.vec.Vec.length] at hle; omega
        have hRle : sizeN tip ≤ pos.val → readF store pos = none := by
          intro hle
          simp only [sizeS, sizeN, alloc.vec.Vec.length] at hsize hfirst hle
          have hb : ¬ pos.val < store.boundary.val := by omega
          simp only [readF, hb, ↓reduceIte]
          apply List.getElem?_eq_none
          omega
        have hlow : dropped store pos = false → readF store pos = none →
            ¬ pos.val < store.boundary.val := by
          intro hd hr hlt
          simp only [readF, hlt, ↓reduceIte] at hr
          simp [dropped, hlt, hr] at hd
        have hne : pos.val < sizeN tip →
            (findF tip pos).or (viewL pos (anc.val.drop start.val)) ≠ some none := by
          intro hlt; rw [← hL]; exact viewL_ne_some_none pos _ tip chainD hlt
        split
        all_goals
          simp only [bind_ok]
          step with replay.spec store anc start tip chainD hsize (Nat.le_of_lt hroom)
            as ⟨s', g1, g2⟩
          step with read.spec s' pos as ⟨applied, happ⟩
          rw [g2 pos] at happ
          subst happ base_post
          by_cases hd : dropped store pos = true
          · have hr := readF_dropped store pos hd
            have hpb : pos < store.boundary := by
              simp only [dropped, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1
            rw [hr]
            simp only [hd, hr, hpb, ↓reduceIte, decide_true, Std.WP.spec_ok]
        · -- The records do not write the node, or write it past an end.
          have hd' : dropped store pos = false := by simpa using hd
          have hap : (match (findF tip pos).or (viewL pos (anc.val.drop start.val)) with
              | some f => f
              | none => readF store pos) = readF store pos := by
            by_cases hle : sizeN tip ≤ pos.val
            · rw [hTle hle, hRle hle]; rfl
            · simp only [hle, ↓reduceIte] at o_post
              rw [hanc, ← Option.or_assoc] at o_post
              have hne' := hne (by omega)
              cases h : (findF tip pos).or (viewL pos (anc.val.drop start.val)) with
              | none => rfl
              | some f =>
                cases f with
                | none => exact absurd h hne'
                | some d => rw [h] at o_post; simp at o_post
          simp only [hd', Bool.false_eq_true, ↓reduceIte, hap]
          cases hr : readF store pos with
          | none =>
            have : ¬ pos < store.boundary := hlow hd' hr
            simp [this]
          | some h => simp
        · -- The records write the node.
          have hd' : dropped store pos = false := by simpa using hd
          rename_i o0 acc
          have hle : ¬ sizeN tip ≤ pos.val := by
            intro hle; simp [hle] at o_post
          simp only [hle, ↓reduceIte] at o_post
          rw [hanc, ← Option.or_assoc] at o_post
          simp only [hd', Bool.false_eq_true, ↓reduceIte]
          cases h : (findF tip pos).or (viewL pos (anc.val.drop start.val)) with
          | some f =>
            cases f with
            | none => exact absurd h (hne (by omega))
            | some d =>
              rw [h] at o_post
              simp only [Option.some_or, Option.join_some, Option.some.injEq] at o_post
              subst o_post
              cases hr : readF store pos with
              | none =>
                have : ¬ pos < store.boundary := hlow hd' hr
                simp only [this, ↓reduceIte, Std.WP.spec_ok, decide_true]
              | some _ => simp
          | none =>
            rw [h] at o_post
            simp only [Option.none_or] at o_post
            have hO : viewL pos (anc.val.take start.val) = some (some acc) := by
              revert o_post
              cases viewL pos (anc.val.take start.val) with
              | none => simp
              | some g =>
                cases g with
                | none => simp
                | some w => intro h; simp only [Option.join_some, Option.some.injEq] at h; rw [h]
            rcases hh acc hO with ⟨held, hr, hv⟩ | ⟨hr, hlt⟩
            · rw [hr]; simp [hv]
            · exact absurd hlt (hlow hd' hr)
      · simp
    · simp
  · simp

end Bytes

end commonware_verification_merkle.formal.overlay_proof
