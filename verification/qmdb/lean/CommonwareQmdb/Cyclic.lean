module

public import Mathlib.Order.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Nodup

/-! # Spans of a sorted cyclic list

The counting argument behind `exclusion`, over any linear order: in a nonempty list of distinct
keys where each key's next is its cyclic successor, exactly one span holds a key not in the list.
Checked; nothing here is trusted.
-/

@[expose] public section

namespace commonware_storage.qmdb.floor.formal

section Cyclic
variable {α β : Type _} [LinearOrder α]

/-- `spans` over a linear order. -/
def spansA (k n x : α) : Prop := if k < n then k < x ∧ x < n else k < x ∨ x < n

instance (k n x : α) : Decidable (spansA k n x) := by unfold spansA; infer_instance

/-- `n` is the cyclic successor of `k` among the keys `f` of `S`. -/
def IsSucc (S : List β) (f : β → α) (k n : α) : Prop :=
  (∃ m ∈ S, f m = n) ∧ (∀ m ∈ S, k < f m → k < n ∧ n ≤ f m) ∧
    ((∀ m ∈ S, ¬ k < f m) → ∀ m ∈ S, n ≤ f m)

theorem exists_max (f : β → α) : ∀ (L : List β), L ≠ [] → ∃ m ∈ L, ∀ m' ∈ L, f m' ≤ f m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp⟩
  | a :: b :: L, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max f (b :: L) (by simp)
    by_cases h : f a ≤ f m
    · exact ⟨m, by simp_all, by
        intro m' hm'
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact h
        · exact hmax m' hm'⟩
    · exact ⟨a, by simp, by
        intro m' hm'
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact le_rfl
        · exact le_trans (hmax m' hm') (le_of_lt (lt_of_not_ge h))⟩

/-- The predecessor of `x`: the largest key below it, or the largest of all when none is. -/
def IsPred (S : List β) (f : β → α) (x : α) (m : β) : Prop :=
  (f m < x ∧ ∀ m' ∈ S, f m' < x → f m' ≤ f m) ∨ ((∀ m' ∈ S, ¬ f m' < x) ∧ ∀ m' ∈ S, f m' ≤ f m)

theorem spans_iff_pred (S : List β) (f nxt : β → α) (x : α) (hx : ∀ m ∈ S, f m ≠ x)
    (l : β) (hs : IsSucc S f (f l) (nxt l)) :
    spansA (f l) (nxt l) x ↔ IsPred S f x l := by
  obtain ⟨⟨m0, hm0, hm0e⟩, h2, h3⟩ := hs
  unfold spansA IsPred
  constructor
  · intro hsp
    split_ifs at hsp with hkn
    · refine Or.inl ⟨hsp.1, fun m' hm' hlt => ?_⟩
      by_contra hc
      have := (h2 m' hm' (lt_of_not_ge hc)).2
      exact absurd (lt_trans (lt_of_lt_of_le hsp.2 this) hlt) (lt_irrefl _)
    · have hnone : ∀ m ∈ S, ¬ f l < f m := fun m hm h => hkn (h2 m hm h).1
      have hmax : ∀ m ∈ S, f m ≤ f l := fun m hm => le_of_not_gt (hnone m hm)
      rcases hsp with h | h
      · exact Or.inl ⟨h, fun m' hm' _ => hmax m' hm'⟩
      · exact Or.inr ⟨fun m' hm' h' => absurd (lt_of_lt_of_le h (h3 hnone m' hm')) (not_lt.2 (le_of_lt h')), hmax⟩
  · intro hp
    split_ifs with hkn
    · rcases hp with ⟨hlx, hmax⟩ | ⟨hnone, hmax⟩
      · refine ⟨hlx, ?_⟩
        rcases lt_trichotomy x (nxt l) with h | h | h
        · exact h
        · exact absurd (hm0e.trans h.symm) (hx m0 hm0)
        · have := hmax m0 hm0 (hm0e ▸ h)
          rw [hm0e] at this
          exact absurd hkn (not_lt.2 this)
      · have := hmax m0 hm0
        rw [hm0e] at this
        exact absurd hkn (not_lt.2 this)
    · rcases hp with ⟨hlx, _⟩ | ⟨hnone, _⟩
      · exact Or.inl hlx
      · right
        rcases lt_trichotomy x (nxt l) with h | h | h
        · exact h
        · exact absurd (hm0e.trans h.symm) (hx m0 hm0)
        · exact absurd (hm0e ▸ h) (hnone m0 hm0)

theorem pred_unique (S : List β) (f : β → α) (x : α) (a b : β) (ha : a ∈ S) (hb : b ∈ S)
    (hpa : IsPred S f x a) (hpb : IsPred S f x b) : f a = f b := by
  unfold IsPred at hpa hpb
  rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact le_antisymm (h4 a ha h1) (h2 b hb h3)
  · exact absurd h1 (h3 a ha)
  · exact absurd h3 (h1 b hb)
  · exact le_antisymm (h4 a ha) (h2 b hb)

theorem pred_exists (S : List β) (f : β → α) (x : α) (hne : S ≠ []) : ∃ m ∈ S, IsPred S f x m := by
  by_cases h : S.filter (fun m => decide (f m < x)) = []
  · obtain ⟨m, hm, hmax⟩ := exists_max f S hne
    refine ⟨m, hm, Or.inr ⟨fun m' hm' hlt => ?_, hmax⟩⟩
    have : m' ∈ S.filter (fun m => decide (f m < x)) := List.mem_filter.2 ⟨hm', by simpa using hlt⟩
    rw [h] at this; simp at this
  · obtain ⟨m, hm, hmax⟩ := exists_max f _ h
    rw [List.mem_filter] at hm
    refine ⟨m, hm.1, Or.inl ⟨by simpa using hm.2, fun m' hm' hlt => hmax m' ?_⟩⟩
    exact List.mem_filter.2 ⟨hm', by simpa using hlt⟩

theorem length_le_one_of_nodup {γ : Type _} (L : List γ) (v : γ) (hnd : L.Nodup)
    (h : ∀ y ∈ L, y = v) : L.length ≤ 1 := by
  rw [List.eq_replicate_iff.2 ⟨rfl, h⟩] at hnd
  exact List.nodup_replicate.1 hnd

/-- In a nonempty cyclic list of distinct keys, exactly one span holds a key not in it. -/
theorem count_spans (S : List β) (f nxt : β → α) (x : α)
    (hnd : (S.map f).Nodup) (hne : S ≠ [])
    (hx : ∀ m ∈ S, f m ≠ x) (hs : ∀ l ∈ S, IsSucc S f (f l) (nxt l)) :
    (S.filter (fun l => decide (spansA (f l) (nxt l) x))).length = 1 := by
  classical
  have hcongr : S.filter (fun l => decide (spansA (f l) (nxt l) x)) =
      S.filter (fun l => decide (IsPred S f x l)) :=
    List.filter_congr (fun l hl => by simp [spans_iff_pred S f nxt x hx l (hs l hl)])
  rw [hcongr]
  obtain ⟨m, hm, hpm⟩ := pred_exists S f x hne
  have hmem : m ∈ S.filter (fun l => decide (IsPred S f x l)) := List.mem_filter.2 ⟨hm, by simpa using hpm⟩
  have hle : ((S.filter (fun l => decide (IsPred S f x l))).map f).length ≤ 1 := by
    apply length_le_one_of_nodup _ (f m)
    · exact hnd.sublist (List.Sublist.map f List.filter_sublist)
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_filter] at hb
      exact pred_unique S f x b m hb.1 hm (by simpa using hb.2) hpm
  rw [List.length_map] at hle
  have : 0 < (S.filter (fun l => decide (IsPred S f x l))).length := List.length_pos_of_mem hmem
  omega

end Cyclic
end commonware_storage.qmdb.floor.formal
