module

public import CommonwareQmdb.Gen.Funs
public import CommonwareQmdb.Cyclic

/-! # Exclusion in an ordered database

Proves `exclusion_sound` and `exclusion_complete` of
`storage/src/qmdb/current/ordered/formal/claims.rs` about production's `excludes`
(`current/ordered/exclusion.rs`). Checked; nothing here is trusted.

Keys are ordered by `toN`, their bytes as naturals under Mathlib's lexicographic
`LinearOrder (List Nat)`, which `bytes_lt` computes. `successor` returns the cyclic successor
(`IsSucc`), so under `linked` no key lies strictly inside a span (soundness), and
`count_spans` shows exactly one span holds an inactive query (completeness).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_verification_qmdb.ordered.formal
open claims.terms model harness

open commonware_verification_qmdb.formal (spansA IsSucc count_spans)

/-- A byte string as a list of naturals, ordered lexicographically. -/
def toN (k : List Std.U8) : List Nat := k.map (·.val)

theorem toN_inj {a b : List Std.U8} (h : toN a = toN b) : a = b := by
  unfold toN at h
  exact List.map_injective_iff.2 (fun x y hxy => by scalar_tac) h

@[simp] theorem deref_val' {α : Type _} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

@[step] theorem bytes_lt_loop.spec (a b : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ a.length) :
    bytes_lt_loop a b i ⦃ r => (r = true ↔ toN (a.val.drop i.val) < toN (b.val.drop i.val)) ⦄ := by
  unfold bytes_lt_loop
  step*
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    simp only [toN, List.map_cons, List.cons_lt_cons_iff]
    subst i3_post i4_post
    have hne : (a.val[i.val]).val ≠ (b.val[i.val]).val := by
      intro h; simp_all [UScalar.eq_equiv]
    simp [hne]
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, r_post, i5_post]
    simp only [toN, List.map_cons, List.cons_lt_cons_iff]
    subst i3_post i4_post
    have he : (a.val[i.val]).val = (b.val[i.val]).val := by
      have := ‹¬(_ != _) = true›
      simpa [bne_iff_ne] using this
    simp [he]
  · have hb : b.val.length ≤ i.val := by scalar_tac
    have ha : i.val < a.val.length := by scalar_tac
    rw [List.drop_eq_nil_of_le hb, List.drop_eq_getElem_cons ha]
    simp only [toN, List.map_cons, List.map_nil, List.not_lt_nil, iff_false]
    simp; scalar_tac
  · have ha : a.val.length = i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le (le_of_eq ha)]
    rcases Nat.lt_or_ge i.val b.val.length with hb | hb
    · rw [List.drop_eq_getElem_cons hb]
      simp only [toN, List.map_cons, List.map_nil, List.nil_lt_cons, iff_true]
      simp; scalar_tac
    · rw [List.drop_eq_nil_of_le hb]
      simp only [toN, List.map_nil, List.not_lt_nil, iff_false]
      simp; scalar_tac
termination_by a.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem bytes_lt.spec (a b : Slice Std.U8) :
    bytes_lt a b ⦃ r => (r = true ↔ toN a.val < toN b.val) ⦄ := by
  unfold bytes_lt
  step*
  simpa using r_post

theorem drop_eq_iff {γ : Type _} {a b : List γ} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    a.drop i = b.drop i ↔ a[i] = b[i] ∧ a.drop (i + 1) = b.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.cons_eq_cons]

@[step] theorem bytes_eq_loop.spec (a b : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ a.length)
    (hl : a.length = b.length) :
    bytes_eq_loop a b i ⦃ r => (r = true ↔ a.val.drop i.val = b.val.drop i.val) ⦄ := by
  unfold bytes_eq_loop
  step*
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    have hne : a.val[i.val] ≠ b.val[i.val] := by
      have h1 : (i2 != i3) = true := ‹_›
      rw [← i2_post, ← i3_post]; simpa using h1
    rw [drop_eq_iff ha hb]
    simp [hne]
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    have he : a.val[i.val] = b.val[i.val] := by
      have h1 : ¬ (i2 != i3) = true := ‹_›
      rw [← i2_post, ← i3_post]; simpa [UScalar.eq_equiv] using h1
    rw [drop_eq_iff ha hb, r_post, i4_post]
    simp [he]
  · have ha : a.val.length ≤ i.val := by scalar_tac
    have hb : b.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le ha, List.drop_eq_nil_of_le hb]
termination_by a.length - i.val
decreasing_by all_goals scalar_decr_tac


@[step] theorem bytes_eq.spec (a b : Slice Std.U8) :
    bytes_eq a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold bytes_eq
  step*
  simpa using r_post

@[step] theorem Bytes.eq.spec (a b : Bytes) :
    Bytes.Insts.CoreCmpPartialEqBytes.eq a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold Bytes.Insts.CoreCmpPartialEqBytes.eq
  step*
  simpa using r_post

@[step] theorem Bytes.lt.spec (a b : Bytes) :
    Bytes.Insts.CoreCmpPartialOrdBytes.lt a b ⦃ r => (r = true ↔ toN a.val < toN b.val) ⦄ := by
  unfold Bytes.Insts.CoreCmpPartialOrdBytes.lt
  step*
  simpa using r_post

/-- The key of update `j`, as naturals. -/
def keyN (u : List (Bytes × Bytes)) (j : Nat) : List Nat := toN ((u[j]?.map (·.1.val)).getD [])

/-- The next key of update `j`, as naturals. -/
def nextN (u : List (Bytes × Bytes)) (j : Nat) : List Nat := toN ((u[j]?.map (·.2.val)).getD [])

theorem keyN_eq (u : List (Bytes × Bytes)) (j : Nat) (h : j < u.length) :
    keyN u j = toN u[j].1.val := by simp [keyN, List.getElem?_eq_getElem h]

theorem nextN_eq (u : List (Bytes × Bytes)) (j : Nat) (h : j < u.length) :
    nextN u j = toN u[j].2.val := by simp [nextN, List.getElem?_eq_getElem h]

theorem keyN_of (u : List (Bytes × Bytes)) (j : Nat) (h : j < u.length) (b x : Bytes)
    (hb : (b, x) = u[j]) : keyN u j = toN b.val ∧ nextN u j = toN x.val := by
  rw [keyN_eq u j h, nextN_eq u j h, ← hb]; simp

@[step] theorem excludes.spec (k n q : Bytes) :
    ordered.exclusion.excludes Bytes.Insts.CoreCmpPartialOrdBytes k n q ⦃ r =>
      r = decide (toN q.val ≠ toN k.val ∧ spansA (toN k.val) (toN n.val) (toN q.val)) ⦄ := by
  unfold ordered.exclusion.excludes core.cmp.impls.PartialEqShared.eq
    core.cmp.impls.PartialOrdShared.lt
  have e1 : Bytes.Insts.CoreCmpPartialOrdBytes.partialEqInst.eq =
      Bytes.Insts.CoreCmpPartialEqBytes.eq := rfl
  have e2 : core.cmp.PartialOrd.lt Bytes.Insts.CoreCmpPartialOrdBytes =
      Bytes.Insts.CoreCmpPartialOrdBytes.lt := rfl
  rw [e1, e2]
  step
  split
  · have := b_post.1 ‹_›
    simp [this]
  · step; step; step
    have hqk : toN q.val ≠ toN k.val := fun h => ‹¬b = true› (b_post.2 (toN_inj h))
    have hkq : toN k.val < toN q.val ↔ ¬ toN q.val < toN k.val :=
      ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) (Ne.symm hqk)⟩
    simp only [spansA, hkq, ne_eq, hqk, not_false_eq_true, true_and]
    cases b1 <;> cases b2 <;> cases before_end <;> simp_all

/-- Whether update `j` excludes `q`. -/
def exclB (u : List (Bytes × Bytes)) (j : Nat) (q : List Nat) : Bool :=
  decide (q ≠ keyN u j ∧ spansA (keyN u j) (nextN u j) q)

@[step] theorem excluded_by.spec (u : Slice (Bytes × Bytes)) (i : Std.Usize) (q : Bytes)
    (h : i.val < u.length) :
    excluded_by u i q ⦃ r => r = exclB u.val i.val (toN q.val) ⦄ := by
  unfold excluded_by
  step*
  obtain ⟨e1, e2⟩ := keyN_of u.val i.val h _ _ b_post
  rw [r_post, exclB, e1, e2]

@[step] theorem is_above.spec (u : Slice (Bytes × Bytes)) (i : Std.Usize) (key : Bytes)
    (h : i.val < u.length) :
    is_above u i key ⦃ r => r = decide (toN key.val < keyN u.val i.val) ⦄ := by
  unfold is_above
  step*
  obtain ⟨e1, -⟩ := keyN_of u.val i.val h _ _ b_post
  rw [e1, Bool.eq_iff_iff]; simpa using r_post

/-- `lower`. -/
def lowerM (u : List (Bytes × Bytes)) (cur : Option Std.Usize) (i : Std.Usize) : Option Std.Usize :=
  match cur with
  | none => some i
  | some c => if keyN u c.val < keyN u i.val then some c else some i

@[step] theorem lower.spec (u : Slice (Bytes × Bytes)) (cur : Option Std.Usize) (i : Std.Usize)
    (hi : i.val < u.length) (hc : ∀ c, cur = some c → c.val < u.length) :
    lower u cur i ⦃ r => r = lowerM u.val cur i ⦄ := by
  unfold lower
  cases cur with
  | none => simp [lowerM]
  | some c =>
    have hc' := hc c rfl
    simp only
    step*
    all_goals
      obtain ⟨e1, -⟩ := keyN_of u.val c.val hc' _ _ b_post
      obtain ⟨e2, -⟩ := keyN_of u.val i.val hi _ _ b1_post
      simp only [deref_val'] at b2_post
      simp only [lowerM, e1, e2]
    · simp [b2_post.1 ‹_›]
    · simp [show ¬ toN b.val < toN b1.val from fun h => ‹¬b2 = true› (b2_post.2 h)]

/-- `o` is an element of `L` with the least key, or `none` if `L` is empty. -/
def IsMin (g : Nat → List Nat) (L : List Nat) : Option Std.Usize → Prop
  | none => L = []
  | some m => m.val ∈ L ∧ ∀ m' ∈ L, ¬ g m' < g m.val

theorem isMin_lower (u : List (Bytes × Bytes)) (L : List Nat) (o : Option Std.Usize) (x : Std.Usize)
    (h : IsMin (keyN u) L o) : IsMin (keyN u) (L ++ [x.val]) (lowerM u o x) := by
  cases o with
  | none =>
    simp only [IsMin] at h
    subst h
    simp [IsMin, lowerM]
  | some c =>
    obtain ⟨hcL, hcmin⟩ := h
    simp only [lowerM]
    split_ifs with hlt
    · refine ⟨List.mem_append_left _ hcL, fun m' hm' => ?_⟩
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hcmin m' hm'
      · simp at hm'; subst hm'; exact lt_asymm hlt
    · refine ⟨by simp, fun m' hm' => ?_⟩
      rcases List.mem_append.1 hm' with hm' | hm'
      · intro h2
        exact hcmin m' hm' (lt_of_lt_of_le h2 (not_lt.1 hlt))
      · simp at hm'; subst hm'; exact lt_irrefl _

@[step] theorem successor_loop.spec (u : Slice (Bytes × Bytes)) (key : Bytes)
    (above least : Option Std.Usize) (i : Std.Usize) (hi : i.val ≤ u.length)
    (ha : IsMin (keyN u.val) ((List.range i.val).filter (fun l => decide (toN key.val < keyN u.val l))) above)
    (hl : IsMin (keyN u.val) (List.range i.val) least) :
    successor_loop u key above least i ⦃ r =>
      IsMin (keyN u.val) ((List.range u.length).filter (fun l => decide (toN key.val < keyN u.val l))) r.1 ∧
      IsMin (keyN u.val) (List.range u.length) r.2 ⦄ := by
  unfold successor_loop
  have hmemL : ∀ (L : List Nat) c, IsMin (keyN u.val) L (some c) → L.Sublist (List.range i.val) →
      c.val < u.length := fun L c h hs => by
    have := List.mem_range.1 (hs.subset h.1); omega
  step*
  · have hlt : i.val < u.length := by scalar_tac
    have hr : List.range (i.val + 1) = List.range i.val ++ [i.val] := List.range_succ
    have hca : ∀ c, above = some c → c.val < u.length := fun c hc =>
      hmemL _ c (hc ▸ ha) List.filter_sublist
    have hcl : ∀ c, least = some c → c.val < u.length := fun c hc =>
      hmemL _ c (hc ▸ hl) (List.Sublist.refl _)
    split
    · step*
      · rw [i2_post, hr, List.filter_append, above1_post]
        have hf : [i.val].filter (fun l => decide (toN key.val < keyN u.val l)) = [i.val] := by
          have hd : decide (toN key.val < keyN u.val i.val) = true := by
            simpa [b_post] using ‹b = true›
          simp [hd]
        rw [hf]
        exact isMin_lower _ _ _ _ ha
      · rw [i2_post, hr, least1_post]
        exact isMin_lower _ _ _ _ hl
    · step*
      · rw [i2_post, hr, List.filter_append]
        have hf : [i.val].filter (fun l => decide (toN key.val < keyN u.val l)) = [] := by
          have hd : decide (toN key.val < keyN u.val i.val) = false := by
            simpa [b_post] using ‹¬b = true›
          simp [hd]
        rw [hf, List.append_nil]
        exact ha
      · rw [i2_post, hr, least1_post]
        exact isMin_lower _ _ _ _ hl
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem isSucc_of_mins (g : Nat → List Nat) (S : List Nat) (kx : List Nat)
    (above least : Option Std.Usize) (hne : S ≠ [])
    (ha : IsMin g (S.filter (fun l => decide (kx < g l))) above) (hl : IsMin g S least) :
    ∃ s, (match above with | none => least | some _ => above) = some s ∧ s.val ∈ S ∧
      IsSucc S g kx (g s.val) := by
  cases above with
  | some a =>
    obtain ⟨haS, hamin⟩ := ha
    rw [List.mem_filter, decide_eq_true_iff] at haS
    refine ⟨a, rfl, haS.1, ⟨a.val, haS.1, rfl⟩, fun m hm hlt => ⟨haS.2, not_lt.1 (hamin m ?_)⟩,
      fun hnone => absurd haS.2 (hnone a.val haS.1)⟩
    exact List.mem_filter.2 ⟨hm, decide_eq_true hlt⟩
  | none =>
    cases least with
    | none => exact absurd hl hne
    | some s =>
      obtain ⟨hsS, hsmin⟩ := hl
      refine ⟨s, rfl, hsS, ⟨s.val, hsS, rfl⟩, fun m hm hlt => ?_, fun _ m hm => not_lt.1 (hsmin m hm)⟩
      have : m ∈ S.filter (fun l => decide (kx < g l)) := List.mem_filter.2 ⟨hm, decide_eq_true hlt⟩
      simp only [IsMin] at ha
      rw [ha] at this; simp at this

@[step] theorem successor.spec (u : Slice (Bytes × Bytes)) (key : Bytes) (hne : 0 < u.length) :
    successor u key ⦃ r => ∃ s, r = some s ∧ s.val < u.length ∧
      IsSucc (List.range u.length) (keyN u.val) (toN key.val) (keyN u.val s.val) ⦄ := by
  unfold successor
  step*
  · simp [IsMin]
  · simp [IsMin]
  all_goals
    have h := isSucc_of_mins _ _ _ above least
      (by simpa [List.range_eq_nil] using Nat.pos_iff_ne_zero.1 hne) above_post above_post1
    simp only [‹above = _›] at h
    obtain ⟨s, hs, hm, hsc⟩ := h
    exact ⟨s, hs, List.mem_range.1 hm, hsc⟩

@[step] theorem links.spec (u : Slice (Bytes × Bytes)) (i : Std.Usize) (h : i.val < u.length) :
    links u i ⦃ r => r = true →
      IsSucc (List.range u.length) (keyN u.val) (keyN u.val i.val) (nextN u.val i.val) ⦄ := by
  unfold links
  step*
  obtain ⟨e1, e2⟩ := keyN_of u.val i.val h _ _ b_post
  have hs := Option.some.inj (o_post.symm.trans ‹o = some s›)
  subst hs
  obtain ⟨e3, -⟩ := keyN_of u.val _ o_post1 _ _ b2_post
  have heq : b2.val = b1.val := by simpa using r_post.1 r_post1
  rw [e1, e2]
  rw [e3, heq] at o_post2
  exact o_post2

@[step] theorem unique_from_loop.spec (u : Slice (Bytes × Bytes)) (i j : Std.Usize)
    (h : i.val < u.length) :
    unique_from_loop u i j ⦃ r => r = true →
      ∀ m, j.val ≤ m → m < u.length → keyN u.val i.val ≠ keyN u.val m ⦄ := by
  unfold unique_from_loop
  step*
  rcases Nat.lt_or_ge m (j.val + 1) with hm | hm
  · have : m = j.val := by omega
    subst this
    obtain ⟨e1, -⟩ := keyN_of u.val i.val h _ _ b_post
    obtain ⟨e2, -⟩ := keyN_of u.val j.val m_post1 _ _ b1_post
    rw [e1, e2]
    intro hh
    apply ‹¬b2 = true›
    rw [b2_post]
    simpa using toN_inj hh
  · exact r_post r_post1 m (by omega) m_post1
termination_by u.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem unique_from.spec (u : Slice (Bytes × Bytes)) (i : Std.Usize) (h : i.val < u.length) :
    unique_from u i ⦃ r => r = true →
      ∀ m, i.val < m → m < u.length → keyN u.val i.val ≠ keyN u.val m ⦄ := by
  unfold unique_from
  step*

/-- What `linked` checks of update `j`. -/
def LinkedAt (u : List (Bytes × Bytes)) (j : Nat) : Prop :=
  (∀ m, j < m → m < u.length → keyN u j ≠ keyN u m) ∧
    IsSucc (List.range u.length) (keyN u) (keyN u j) (nextN u j)

@[step] theorem linked_loop.spec (u : Slice (Bytes × Bytes)) (i : Std.Usize) :
    linked_loop u i ⦃ r => r = true → ∀ j, i.val ≤ j → j < u.length → LinkedAt u.val j ⦄ := by
  unfold linked_loop
  step*
  rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
  · have : j = i.val := by omega
    subst this
    exact ⟨b_post ‹_›, b1_post ‹_›⟩
  · exact r_post r_post1 j (by omega) j_post1
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem active_loop.spec (u : Slice (Bytes × Bytes)) (key : Bytes) (i : Std.Usize) :
    active_loop u key i ⦃ r => (r = true ↔ ∃ j, i.val ≤ j ∧ j < u.length ∧ keyN u.val j = toN key.val) ⦄ := by
  unfold active_loop
  step*
  · have hlt : i.val < u.length := by scalar_tac
    obtain ⟨e1, -⟩ := keyN_of u.val i.val hlt _ _ b_post
    refine iff_of_true trivial ⟨i.val, le_rfl, hlt, ?_⟩
    rw [e1]; simpa using congrArg toN (b1_post.1 ‹_›)
  · have hlt : i.val < u.length := by scalar_tac
    obtain ⟨e1, -⟩ := keyN_of u.val i.val hlt _ _ b_post
    rw [r_post]
    constructor
    · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
      · have : j = i.val := by omega
        subst this
        exfalso; apply ‹¬b1 = true›; rw [b1_post]
        rw [e1] at h3; simpa using toN_inj h3
      · exact ⟨j, by omega, h2, h3⟩
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem excluding_loop.spec (u : Slice (Bytes × Bytes)) (q : Bytes) (count i : Std.Usize)
    (hc : count.val ≤ i.val) (hi : i.val ≤ u.length) :
    excluding_loop u q count i ⦃ r =>
      r.val = count.val + ((List.range' i.val (u.length - i.val)).filter
        (fun j => exclB u.val j (toN q.val))).length ⦄ := by
  unfold excluding_loop
  step*
  · have hlt : i.val < u.length := by scalar_tac
    have hr : List.range' i.val (u.length - i.val) = i.val :: List.range' (i.val + 1) (u.length - (i.val + 1)) := by
      rw [show u.length - i.val = (u.length - (i.val + 1)) + 1 by omega, List.range'_succ]
    rw [hr, List.filter_cons]
    split
    · step*
    · step*
  · have : u.length - i.val = 0 := by scalar_tac
    simp [this]
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- No key lies strictly inside the span from a key to its cyclic successor. -/
theorem not_spans_key (S : List Nat) (g : Nat → List Nat) (k n : List Nat) (j : Nat) (hj : j ∈ S)
    (hs : IsSucc S g k n) : ¬ spansA k n (g j) := by
  obtain ⟨-, h2, h3⟩ := hs
  unfold spansA
  split_ifs with hkn
  · rintro ⟨hk, hn⟩
    exact absurd (h2 j hj hk).2 (not_le.2 hn)
  · rintro (hk | hn)
    · exact hkn (h2 j hj hk).1
    · by_cases hex : ∃ m ∈ S, k < g m
      · obtain ⟨m, hm, hkm⟩ := hex
        exact hkn (h2 m hm hkm).1
      · simp only [not_exists, not_and] at hex
        exact absurd (h3 hex j hj) (not_le.2 hn)

theorem exclusion_sound_true (updates : Slice (Bytes × Bytes)) (i : Std.Usize) (query : Bytes) :
    claims.exclusion_sound updates i query ⦃ r => r = true ⦄ := by
  unfold claims.exclusion_sound
  step*
  have hi : i.val < updates.length := by scalar_tac
  have hL := (b_post ‹_› i.val (Nat.zero_le _) hi).2
  have hx : exclB updates.val i.val (toN query.val) = true := b1_post ▸ ‹b1 = true›
  simp only [exclB, decide_eq_true_eq] at hx
  simp only [decide_eq_true_eq]
  rw [b2_post]
  rintro ⟨j, -, hj, hk⟩
  exact not_spans_key _ _ _ _ j (List.mem_range.2 hj) hL (hk ▸ hx.2)

theorem exclusion_complete_true (updates : Slice (Bytes × Bytes)) (query : Bytes) :
    claims.exclusion_complete updates query ⦃ r => r = true ⦄ := by
  unfold claims.exclusion_complete
  step*
  have hL := fun j hj => b_post ‹_› j (Nat.zero_le _) hj
  have hna : ∀ j, j < updates.length → keyN updates.val j ≠ toN query.val :=
    fun j hj he => ‹¬b1 = true› (b1_post.2 ⟨j, Nat.zero_le _, hj, he⟩)
  have hne : updates.length ≠ 0 := fun h => ‹¬updates.len = 0#usize› (by scalar_tac)
  have hcount : ((List.range updates.length).filter
      (fun j => decide (spansA (keyN updates.val j) (nextN updates.val j) (toN query.val)))).length = 1 := by
    apply count_spans
    · apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy ((hL x hx).1 y h hy)
      · exact h
      · exact absurd hxy.symm ((hL y hy).1 x h hx)
    · simpa [List.range_eq_nil] using hne
    · intro m hm; exact hna m (List.mem_range.1 hm)
    · intro l hl; exact (hL l (List.mem_range.1 hl)).2
  have hcongr : (List.range' 0 (updates.length - 0)).filter (fun j => exclB updates.val j (toN query.val)) =
      (List.range updates.length).filter
        (fun j => decide (spansA (keyN updates.val j) (nextN updates.val j) (toN query.val))) := by
    rw [Nat.sub_zero, ← List.range_eq_range']
    apply List.filter_congr
    intro j hj
    have := hna j (List.mem_range.1 hj)
    simp [exclB, Ne.symm this]
  rw [hcongr, hcount] at i1_post
  simp only [decide_eq_true_eq]
  scalar_tac

end commonware_verification_qmdb.ordered.formal

