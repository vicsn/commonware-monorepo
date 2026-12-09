module

public import CommonwareQmdb.Gen.Funs
public import CommonwareQmdb.Cyclic

/-! # Exclusion in an ordered database

Proves `exclusion_sound` and `exclusion_complete` of
`storage/src/qmdb/current/ordered/formal/claims.rs` about production's `excludes`
(`current/ordered/exclusion.rs`). Checked; nothing here is trusted.

Keys are ordered by `toN`, their bytes as naturals under Mathlib's lexicographic
`LinearOrder (List Nat)`, which `bytes_lt` computes. Production's binary search `next_index`
(`current/ordered/successor.rs`) returns the cyclic successor (`IsSucc`) among strictly ascending
keys, so under `linked` no key lies strictly inside a span (soundness), and `count_spans` shows exactly one span holds an inactive query (completeness).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_verification_qmdb.ordered.formal
open claims.terms environment.harness
open commonware_verification_qmdb.formal_hash (bytes_eq bytes_eq_loop)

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

@[step] theorem Key.eq.spec (a b : Key) :
    Key.Insts.CoreCmpPartialEqKey.eq a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold Key.Insts.CoreCmpPartialEqKey.eq
  step*
  simpa using r_post

@[step] theorem Key.lt.spec (a b : Key) :
    Key.Insts.CoreCmpPartialOrdKey.lt a b ⦃ r => (r = true ↔ toN a.val < toN b.val) ⦄ := by
  unfold Key.Insts.CoreCmpPartialOrdKey.lt
  step*
  simpa using r_post

/-- Key `j` of `u`, as naturals. -/
def kN (u : List Key) (j : Nat) : List Nat := toN ((u[j]?.map (·.val)).getD [])

theorem kN_eq (u : List Key) (j : Nat) (h : j < u.length) : kN u j = toN u[j].val := by
  simp [kN, List.getElem?_eq_getElem h]

@[step] theorem excludes.spec (k n q : Key) :
    ordered.exclusion.excludes Key.Insts.CoreCmpPartialOrdKey k n q ⦃ r =>
      r = decide (toN q.val ≠ toN k.val ∧ spansA (toN k.val) (toN n.val) (toN q.val)) ⦄ := by
  unfold ordered.exclusion.excludes core.cmp.impls.PartialEqShared.eq
    core.cmp.impls.PartialOrdShared.lt
  have e1 : Key.Insts.CoreCmpPartialOrdKey.partialEqInst.eq =
      Key.Insts.CoreCmpPartialEqKey.eq := rfl
  have e2 : core.cmp.PartialOrd.lt Key.Insts.CoreCmpPartialOrdKey =
      Key.Insts.CoreCmpPartialOrdKey.lt := rfl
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
def exclB (ks ns : List Key) (j : Nat) (q : List Nat) : Bool :=
  decide (q ≠ kN ks j ∧ spansA (kN ks j) (kN ns j) q)

@[step] theorem excluded_by.spec (ks ns : Slice Key) (i : Std.Usize) (q : Key)
    (h : i.val < ks.length) (h' : i.val < ns.length) :
    excluded_by ks ns i q ⦃ r => r = exclB ks.val ns.val i.val (toN q.val) ⦄ := by
  unfold excluded_by
  step*
  rw [r_post, exclB, kN_eq _ _ h, kN_eq _ _ h', k_post, k1_post]

/-- The keys are strictly ascending. -/
def Asc (u : List Key) : Prop := ∀ a b, a < b → b < u.length → kN u a < kN u b

theorem asc_le {u : List Key} (ha : Asc u) {a b : Nat} (h : a ≤ b) (hb : b < u.length) :
    kN u a ≤ kN u b := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact le_of_lt (ha a b h hb)
  · rw [h]

@[step] theorem ascending_loop.spec (u : Slice Key) (i : Std.Usize) (hi : 1 ≤ i.val) :
    claims.terms.ascending_loop u i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < u.length → kN u.val (j - 1) < kN u.val j ⦄ := by
  unfold claims.terms.ascending_loop
  step*
  rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
  · have : j = i.val := by omega
    subst this
    have hlt : i.val < u.val.length := by scalar_tac
    have e : i.val - 1 = i2.val := by scalar_tac
    have hlt2 : i2.val < u.val.length := by omega
    rw [e, kN_eq _ _ hlt2, kN_eq _ _ hlt, ← k_post, ← k1_post]
    simpa using b_post.1 ‹_›
  · exact r_post r_post1 j (by omega) j_post1
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem ascending.spec (u : Slice Key) :
    claims.terms.ascending u ⦃ r => r = true → Asc u.val ⦄ := by
  unfold claims.terms.ascending
  step*
  intro a b hab hb
  have hs := r_post ‹_›
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := hs (b + 1) (by simp) (by simpa using hb)
    simp only [Nat.add_sub_cancel] at h1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h | h
    · exact lt_trans (ih h (by omega)) h1
    · rw [h]; exact h1

@[step] theorem next_index_loop.spec (u : Slice Key) (key : Key) (lo hi : Std.Usize)
    (hasc : Asc u.val) (hlh : lo.val ≤ hi.val) (hh : hi.val ≤ u.length)
    (hlo : ∀ j, j < lo.val → ¬ toN key.val < kN u.val j)
    (hhi : ∀ j, hi.val ≤ j → j < u.length → toN key.val < kN u.val j) :
    ordered.successor.next_index_loop Key.Insts.CoreCmpPartialOrdKey key u lo hi ⦃ r =>
      r.val ≤ u.length ∧ (∀ j, j < r.val → ¬ toN key.val < kN u.val j) ∧
        (∀ j, r.val ≤ j → j < u.length → toN key.val < kN u.val j) ⦄ := by
  unfold ordered.successor.next_index_loop
  have e2 : core.cmp.PartialOrd.lt Key.Insts.CoreCmpPartialOrdKey =
      Key.Insts.CoreCmpPartialOrdKey.lt := rfl
  step*
  · intro j hj hj'
    have hm : mid.val < u.val.length := by scalar_tac
    have hk : toN key.val < kN u.val mid.val := by
      rw [kN_eq _ _ hm, ← t_post]; exact b_post.1 ‹_›
    exact lt_of_lt_of_le hk (asc_le hasc hj hj')
  · exact ⟨r_post, r_post1, r_post2⟩
  · intro j hj
    have hm : mid.val < u.val.length := by scalar_tac
    have hk : ¬ toN key.val < kN u.val mid.val := by
      rw [kN_eq _ _ hm, ← t_post]; exact fun h => ‹¬b = true› (b_post.2 h)
    rcases Nat.lt_or_ge j lo.val with hj' | hj'
    · exact hlo j hj'
    · exact fun h => hk (lt_of_lt_of_le h (asc_le hasc (by omega) hm))
  · exact ⟨r_post, r_post1, r_post2⟩
  · have : lo.val = hi.val := by scalar_tac
    exact ⟨by omega, hlo, fun j hj => hhi j (by omega)⟩
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem next_index.spec (u : Slice Key) (key : Key) (hasc : Asc u.val)
    (hne : 0 < u.length) :
    ordered.successor.next_index Key.Insts.CoreCmpPartialOrdKey key u ⦃ r =>
      r.val < u.length ∧
        IsSucc (List.range u.length) (kN u.val) (toN key.val) (kN u.val r.val) ⦄ := by
  unfold ordered.successor.next_index
  step*
  · refine ⟨by scalar_tac, ⟨lo.val, List.mem_range.2 (by scalar_tac), rfl⟩, fun m hm hlt => ?_,
      fun hnone => absurd (lo_post2 lo.val le_rfl (by scalar_tac)) (hnone lo.val
        (List.mem_range.2 (by scalar_tac)))⟩
    rw [List.mem_range] at hm
    have hlm : lo.val ≤ m := by
      by_contra h; exact lo_post1 m (by omega) hlt
    exact ⟨lo_post2 lo.val le_rfl (by scalar_tac), asc_le hasc hlm hm⟩
  · have hlo : lo.val = u.length := by scalar_tac
    refine ⟨by simpa using hne, ⟨0, List.mem_range.2 hne, by simp⟩, fun m hm hlt => ?_,
      fun _ m hm => ?_⟩
    · rw [List.mem_range] at hm
      exact absurd hlt (lo_post1 m (by omega))
    · rw [List.mem_range] at hm
      simpa using asc_le hasc (Nat.zero_le m) hm

@[step] theorem linked_loop.spec (ks ns : Slice Key) (i : Std.Usize) (hasc : Asc ks.val)
    (hl : ns.length = ks.length) :
    claims.terms.linked_loop ks ns i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < ks.length →
        IsSucc (List.range ks.length) (kN ks.val) (kN ks.val j) (kN ns.val j) ⦄ := by
  unfold claims.terms.linked_loop
  step*
  rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
  · have : j = i.val := by omega
    subst this
    have hi : i.val < ks.val.length := by scalar_tac
    have hi' : i.val < ns.val.length := by scalar_tac
    have hi2 : i2.val < ks.val.length := by scalar_tac
    have hk : toN k.val = kN ks.val i.val := by rw [kN_eq _ _ hi, k_post]
    have heq : kN ks.val i2.val = kN ns.val i.val := by
      rw [kN_eq _ _ hi2, kN_eq _ _ hi', ← k1_post, ← k2_post]
      simp only [deref_val'] at b_post
      rw [b_post.1 ‹_›]
    rw [← heq, ← hk]
    exact i2_post1
  · exact r_post r_post1 j (by omega) ‹_›
termination_by ks.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- What `linked` checks. -/
def Linked (ks ns : List Key) : Prop :=
  ns.length = ks.length ∧ Asc ks ∧
    ∀ j, j < ks.length → IsSucc (List.range ks.length) (kN ks) (kN ks j) (kN ns j)

@[step] theorem linked.spec (ks ns : Slice Key) :
    claims.terms.linked ks ns ⦃ r => r = true → Linked ks.val ns.val ⦄ := by
  unfold claims.terms.linked
  step*
  have hl : ns.length = ks.length := by
    have : ¬ (ns.len != ks.len) = true := ‹_›
    simp at this; scalar_tac
  have hasc := b_post ‹_›
  exact ⟨by simpa using hl, hasc, fun j hj => r_post r_post1 j (Nat.zero_le _) (by simpa using hj)⟩

@[step] theorem active_loop.spec (u : Slice Key) (key : Key) (i : Std.Usize) :
    claims.terms.active_loop u key i ⦃ r =>
      (r = true ↔ ∃ j, i.val ≤ j ∧ j < u.length ∧ kN u.val j = toN key.val) ⦄ := by
  unfold claims.terms.active_loop
  step*
  · have hlt : i.val < u.length := by scalar_tac
    refine iff_of_true trivial ⟨i.val, le_rfl, hlt, ?_⟩
    rw [kN_eq _ _ hlt, ← k_post]; simpa using congrArg toN (b_post.1 ‹_›)
  · have hlt : i.val < u.length := by scalar_tac
    rw [r_post]
    constructor
    · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
      · have : j = i.val := by omega
        subst this
        exfalso; apply ‹¬b = true›; rw [b_post]
        rw [kN_eq _ _ hlt, ← k_post] at h3; simpa using toN_inj h3
      · exact ⟨j, by omega, h2, h3⟩
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem excluding_loop.spec (ks ns : Slice Key) (q : Key) (count i : Std.Usize)
    (hl : ns.length = ks.length) (hc : count.val ≤ i.val) (hi : i.val ≤ ks.length) :
    excluding_loop ks ns q count i ⦃ r =>
      r.val = count.val + ((List.range' i.val (ks.length - i.val)).filter
        (fun j => exclB ks.val ns.val j (toN q.val))).length ⦄ := by
  unfold excluding_loop
  step*
  · have hlt : i.val < ks.length := by scalar_tac
    have hr : List.range' i.val (ks.length - i.val) =
        i.val :: List.range' (i.val + 1) (ks.length - (i.val + 1)) := by
      rw [show ks.length - i.val = (ks.length - (i.val + 1)) + 1 by omega, List.range'_succ]
    rw [hr, List.filter_cons]
    split
    · step*
    · step*
  · have : ks.length - i.val = 0 := by scalar_tac
    simp [this]
termination_by ks.length - i.val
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

theorem exclusion_sound_true (input : claims.inputs.ExclusionSound) :
    claims.exclusion_sound input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, i, query⟩ := input
  unfold claims.exclusion_sound
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  step*
  have hi : i.val < keys.length := by scalar_tac
  have hL := b_post ‹_›
  have hn : i.val < nexts.length := by have := hL.1; scalar_tac
  step*
  have hx : exclB keys.val nexts.val i.val (toN query.val) = true := b1_post ▸ ‹b1 = true›
  simp only [exclB, decide_eq_true_eq] at hx
  simp only [decide_eq_true_eq]
  rw [b2_post]
  rintro ⟨j, -, hj, hk⟩
  have hL' := b_post ‹_›
  exact not_spans_key _ _ _ _ j (List.mem_range.2 hj) (hL'.2.2 i.val (by scalar_tac)) (hk ▸ hx.2)

theorem exclusion_complete_true (input : claims.inputs.ExclusionComplete) :
    claims.exclusion_complete input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, query⟩ := input
  unfold claims.exclusion_complete
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  step*
  · have hL := b_post ‹_›
    have := hL.1
    scalar_tac
  · have hL := b_post ‹_›
    have hna : ∀ j, j < keys.length → kN keys.val j ≠ toN query.val :=
      fun j hj he => ‹¬b1 = true› (b1_post.2 ⟨j, Nat.zero_le _, hj, he⟩)
    have hne : keys.length ≠ 0 := fun h => ‹¬keys.len = 0#usize› (by scalar_tac)
    have hcount : ((List.range keys.length).filter
        (fun j => decide (spansA (kN keys.val j) (kN nexts.val j) (toN query.val)))).length = 1 := by
      apply count_spans
      · apply List.Nodup.map_on _ List.nodup_range
        intro x hx y hy hxy
        rw [List.mem_range] at hx hy
        rcases lt_trichotomy x y with h | h | h
        · exact absurd hxy (ne_of_lt (hL.2.1 x y h hy))
        · exact h
        · exact absurd hxy (ne_of_gt (hL.2.1 y x h hx))
      · simpa [List.range_eq_nil] using hne
      · intro m hm; exact hna m (List.mem_range.1 hm)
      · intro l hl; exact hL.2.2 l (List.mem_range.1 hl)
    have hcongr : (List.range' 0 (keys.length - 0)).filter
        (fun j => exclB keys.val nexts.val j (toN query.val)) =
        (List.range keys.length).filter
          (fun j => decide (spansA (kN keys.val j) (kN nexts.val j) (toN query.val))) := by
      rw [Nat.sub_zero, ← List.range_eq_range']
      apply List.filter_congr
      intro j hj
      have := hna j (List.mem_range.1 hj)
      simp [exclB, Ne.symm this]
    rw [hcongr, hcount] at i1_post
    simp only [decide_eq_true_eq]
    scalar_tac

end commonware_verification_qmdb.ordered.formal
