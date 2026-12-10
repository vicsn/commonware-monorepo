module

public import CommonwareMerkle.Accepts

/-! # Production's code over `Pair` walks two proofs at once

`Pair` and `Both` from `storage/src/merkle/formal/environment/extract.rs` run two computations
over one `Nodes` in lockstep and record a collision where they agree on a digest but not on its
inputs. Each side of a run over `Pair` is the run over `nodes` (`Hom`), and a run whose two
sides end in the same bytes without a recorded collision had the same inputs all the way down
(`Clean`). From these: the specs of `extract`, `fold_both` and `extract_root`. Checked; nothing
here is trusted.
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

/-- `Pair`'s implementation of `Nodes`. -/
abbrev PairNodes (H : element.Nodes N D) (A : core.convert.AsRef D (Slice Std.U8)) :
    element.Nodes (Pair N) (Both D) :=
  Pair.Insts.Commonware_verification_merkleElementNodesBoth H A

/-- The bytes of the first digest, so that `Lawful` applies to `Pair`; the proofs never read
them. -/
def bothRef (A : core.convert.AsRef D (Slice Std.U8)) :
    core.convert.AsRef (Both D) (Slice Std.U8) where
  as_ref v := A.as_ref v.a

theorem either_eq (C : core.marker.Copy D) (x y : Found D) :
    either C x y = ok (match x with | .Nothing => y | .Collision _ => x) := by
  unfold either; cases x <;> rfl

@[step] theorem collision.spec (C : core.marker.Copy D) (x : Found D) :
    collision C x ⦃ r => r = match x with | .Nothing => none | .Collision c => some c ⦄ := by
  unfold collision; cases x <;> simp

section Ops

variable (law : Lawful H A nodes)

/-- Both sides have the same bytes and no collision was recorded on the way. -/
def Clean (v : Both D) : Prop := v.found = .Nothing ∧ viewF law v.a = viewF law v.b

/-- A recorded collision satisfies `P`. -/
def Sound (P : Collision D → Prop) (v : Both D) : Prop := ∀ c, v.found = .Collision c → P c

theorem differs_eq (da db la ra lb rb : D) :
    differs A da db la ra lb rb = ok (decide (viewF law da = viewF law db ∧
        ¬(viewF law la = viewF law lb ∧ viewF law ra = viewF law rb))) := by
  obtain ⟨d, hd, hp⟩ := spec_exists (differs.spec law da db la ra lb rb)
  rw [hd]
  congr
  by_cases h : viewF law da = viewF law db ∧
      ¬(viewF law la = viewF law lb ∧ viewF law ra = viewF law rb)
  · simp [h, hp.mpr h]
  · have : d = false := by
      cases d
      · rfl
      · exact absurd (hp.mp rfl) h
    rw [this]
    exact (decide_eq_false h).symm

theorem fold_eq (a b : D) : H.fold nodes a b = ok (foldF law a b) :=
  Classical.choose_spec (law.fold_ok a b)

theorem commit_eq (n : Std.U64) (i : Std.Usize) (f : D) :
    H.commit nodes n i f = ok (commitF law n i f) :=
  Classical.choose_spec (law.commit_ok n i f)

theorem pair_leaf (b : Slice Std.U8) (p : Std.U64) (e : Slice Std.U8) :
    ∃ f, (PairNodes H A).leaf_digest ⟨nodes, b⟩ p e = ok ⟨leafF law p e, leafF law p b, f⟩ ∧
      (∀ c, f = .Collision c → Collides law e b c) ∧
      (f = .Nothing → viewF law (leafF law p e) = viewF law (leafF law p b) → e = b) := by
  obtain ⟨q, hq, hqp⟩ := spec_exists (bytes_eq.spec e b)
  simp only [PairNodes, Pair.Insts.Commonware_verification_merkleElementNodesBoth,
    Pair.Insts.Commonware_verification_merkleElementNodesBoth.leaf_digest, leaf_eq law, bind_ok,
    hq, same_eq law]
  by_cases he : e = b
  · simp [hqp.mpr he, he]
  · have : q = false := by cases q <;> simp_all
    by_cases hv : viewF law (leafF law p e) = viewF law (leafF law p b) <;>
      simp [this, hv, he, Collides]

theorem pair_node (b : Slice Std.U8) (p : Std.U64) (x y : Both D) :
    ∃ f, (PairNodes H A).node_digest ⟨nodes, b⟩ p x y =
        ok ⟨nodeF law p x.a y.a, nodeF law p x.b y.b, f⟩ ∧
      (∀ c, f = .Collision c → x.found = .Collision c ∨ y.found = .Collision c ∨
        ∀ a b, Collides law a b c) ∧
      (f = .Nothing → viewF law (nodeF law p x.a y.a) = viewF law (nodeF law p x.b y.b) →
        Clean law x ∧ Clean law y) := by
  simp only [PairNodes, Pair.Insts.Commonware_verification_merkleElementNodesBoth,
    Pair.Insts.Commonware_verification_merkleElementNodesBoth.node_digest, node_eq law, bind_ok,
    differs_eq law, either_eq]
  by_cases hv : viewF law (nodeF law p x.a y.a) = viewF law (nodeF law p x.b y.b) <;>
    by_cases hi : viewF law x.a = viewF law x.b ∧ viewF law y.a = viewF law y.b <;>
    cases hx : x.found <;> cases hy : y.found <;>
    simp_all [Clean, Collides]

theorem pair_fold (b : Slice Std.U8) (x y : Both D) :
    ∃ f, (PairNodes H A).fold ⟨nodes, b⟩ x y =
        ok ⟨foldF law x.a y.a, foldF law x.b y.b, f⟩ ∧
      (∀ c, f = .Collision c → x.found = .Collision c ∨ y.found = .Collision c ∨
        ∀ a b, Collides law a b c) ∧
      (f = .Nothing → viewF law (foldF law x.a y.a) = viewF law (foldF law x.b y.b) →
        Clean law x ∧ Clean law y) := by
  simp only [PairNodes, Pair.Insts.Commonware_verification_merkleElementNodesBoth,
    Pair.Insts.Commonware_verification_merkleElementNodesBoth.fold,
    fold_eq law, bind_ok, differs_eq law, either_eq]
  by_cases hv : viewF law (foldF law x.a y.a) = viewF law (foldF law x.b y.b) <;>
    by_cases hi : viewF law x.a = viewF law x.b ∧ viewF law y.a = viewF law y.b <;>
    cases hx : x.found <;> cases hy : y.found <;>
    simp_all [Clean, Collides]

theorem pair_commit (b : Slice Std.U8) (n : Std.U64) (i : Std.Usize) (x : Both D) :
    ∃ f, (PairNodes H A).commit ⟨nodes, b⟩ n i x =
        ok ⟨commitF law n i x.a, commitF law n i x.b, f⟩ ∧
      (∀ c, f = .Collision c → x.found = .Collision c ∨ ∀ a b, Collides law a b c) ∧
      (f = .Nothing → viewF law (commitF law n i x.a) = viewF law (commitF law n i x.b) →
        Clean law x) := by
  simp only [PairNodes, Pair.Insts.Commonware_verification_merkleElementNodesBoth,
    Pair.Insts.Commonware_verification_merkleElementNodesBoth.commit,
    commit_eq law, bind_ok, same_eq law, either_eq]
  by_cases hv : viewF law (commitF law n i x.a) = viewF law (commitF law n i x.b) <;>
    by_cases hi : viewF law x.a = viewF law x.b <;>
    cases hx : x.found <;>
    simp_all [Clean, Collides]

end Ops

/-- `Pair` over lawful `nodes` is lawful. -/
theorem pairLaw (law : Lawful H A nodes) (b : Slice Std.U8) : Lawful (PairNodes H A) (bothRef A) (⟨nodes, b⟩ : Pair N) where
  children_ok := law.children_ok
  leaf_ok p e := let ⟨_, h, _⟩ := pair_leaf law b p e; ⟨_, h⟩
  node_ok p x y := let ⟨_, h, _⟩ := pair_node law b p x y; ⟨_, h⟩
  fold_ok x y := let ⟨_, h, _⟩ := pair_fold law b x y; ⟨_, h⟩
  commit_ok n i x := let ⟨_, h, _⟩ := pair_commit law b n i x; ⟨_, h⟩
  backward_ok := law.backward_ok
  peaks_ok := law.peaks_ok
  as_ref_ok d := law.as_ref_ok d.a

section Run

variable (law : Lawful H A nodes) (b : Slice Std.U8)

theorem pair_leafF (p : Std.U64) (e : Slice Std.U8) :
    (leafF (pairLaw law b) p e).a = leafF law p e ∧ (leafF (pairLaw law b) p e).b = leafF law p b ∧
      Sound (Collides law e b) (leafF (pairLaw law b) p e) ∧
      (Clean law (leafF (pairLaw law b) p e) → e = b) := by
  obtain ⟨f, hf, h1, h2⟩ := pair_leaf law b p e
  have := (leaf_eq (pairLaw law b) p e).symm.trans hf
  rw [ok.injEq] at this
  rw [this]
  exact ⟨rfl, rfl, h1, fun c => h2 c.1 c.2⟩

theorem pair_nodeF (p : Std.U64) (x y : Both D) :
    (nodeF (pairLaw law b) p x y).a = nodeF law p x.a y.a ∧
      (nodeF (pairLaw law b) p x y).b = nodeF law p x.b y.b ∧
      (∀ c, (nodeF (pairLaw law b) p x y).found = .Collision c → x.found = .Collision c ∨
        y.found = .Collision c ∨ ∀ a b, Collides law a b c) ∧
      (Clean law (nodeF (pairLaw law b) p x y) → Clean law x ∧ Clean law y) := by
  obtain ⟨f, hf, h1, h2⟩ := pair_node law b p x y
  have := (node_eq (pairLaw law b) p x y).symm.trans hf
  rw [ok.injEq] at this
  rw [this]
  exact ⟨rfl, rfl, h1, fun c => h2 c.1 c.2⟩

theorem pair_foldF (x y : Both D) :
    (foldF (pairLaw law b) x y).a = foldF law x.a y.a ∧
      (foldF (pairLaw law b) x y).b = foldF law x.b y.b ∧
      (∀ c, (foldF (pairLaw law b) x y).found = .Collision c → x.found = .Collision c ∨
        y.found = .Collision c ∨ ∀ a b, Collides law a b c) ∧
      (Clean law (foldF (pairLaw law b) x y) → Clean law x ∧ Clean law y) := by
  obtain ⟨f, hf, h1, h2⟩ := pair_fold law b x y
  have := (fold_eq (pairLaw law b) x y).symm.trans hf
  rw [ok.injEq] at this
  rw [this]
  exact ⟨rfl, rfl, h1, fun c => h2 c.1 c.2⟩

theorem pair_commitF (n : Std.U64) (i : Std.Usize) (x : Both D) :
    (commitF (pairLaw law b) n i x).a = commitF law n i x.a ∧
      (commitF (pairLaw law b) n i x).b = commitF law n i x.b ∧
      (∀ c, (commitF (pairLaw law b) n i x).found = .Collision c → x.found = .Collision c ∨
        ∀ a b, Collides law a b c) ∧
      (Clean law (commitF (pairLaw law b) n i x) → Clean law x) := by
  obtain ⟨f, hf, h1, h2⟩ := pair_commit law b n i x
  have := (commit_eq (pairLaw law b) n i x).symm.trans hf
  rw [ok.injEq] at this
  rw [this]
  exact ⟨rfl, rfl, h1, fun c => h2 c.1 c.2⟩

theorem pair_childrenF (p : Std.U64) (h : Std.U32) :
    childrenF (pairLaw law b) p h = childrenF law p h := by
  have := (children_eq (pairLaw law b) p h).symm.trans (children_eq law p h)
  rw [ok.injEq] at this
  exact this

theorem pair_childrenN (p : Std.U64) (n : Nat) :
    childrenN (pairLaw law b) p n = childrenN law p n := by
  unfold childrenN
  split
  · exact pair_childrenF law b p _
  · rfl

theorem pair_backwardF : backwardF (pairLaw law b) = backwardF law := by
  have := (Classical.choose_spec (pairLaw law b).backward_ok).symm.trans
    (Classical.choose_spec law.backward_ok)
  rw [ok.injEq] at this
  exact this

theorem pair_layoutF (n : Std.U64) (i : Std.Usize) (l : Std.U64) :
    layoutF (pairLaw law b) n i l = layoutF law n i l := by
  have h1 := single_layout_eq (pairLaw law b) n i l
  have e : range.single_layout (PairNodes H A) (⟨nodes, b⟩ : Pair N) n i l =
      range.single_layout H nodes n i l := rfl
  rw [e, single_layout_eq law] at h1
  rw [ok.injEq] at h1
  exact h1.symm

/-! ## Each side of a run over `Pair` is the run over `nodes` -/

/-- A projection of `Both` to one side, with the element that side hashes when the run over
`Pair` hashes `e`. -/
structure Side (e : Slice Std.U8) (π : Both D → D) (e' : Slice Std.U8) : Prop where
  leaf : ∀ p, π (leafF (pairLaw law b) p e) = leafF law p e'
  node : ∀ p x y, π (nodeF (pairLaw law b) p x y) = nodeF law p (π x) (π y)
  fold : ∀ x y, π (foldF (pairLaw law b) x y) = foldF law (π x) (π y)
  commit : ∀ n i x, π (commitF (pairLaw law b) n i x) = commitF law n i (π x)

theorem side_a (e : Slice Std.U8) : Side law b e Both.a e :=
  ⟨fun p => (pair_leafF law b p e).1, fun p x y => (pair_nodeF law b p x y).1,
    fun x y => (pair_foldF law b x y).1, fun n i x => (pair_commitF law b n i x).1⟩

theorem side_b (e : Slice Std.U8) : Side law b e Both.b b :=
  ⟨fun p => (pair_leafF law b p e).2.1, fun p x y => (pair_nodeF law b p x y).2.1,
    fun x y => (pair_foldF law b x y).2.1, fun n i x => (pair_commitF law b n i x).2.1⟩

variable {b} {e e' : Slice Std.U8} {π : Both D → D}

theorem side_recon (side : Side law b e π e') (s : List (Both D)) :
    ∀ (n : Nat) (p : Std.U64) (o c : Nat),
      (reconN (pairLaw law b) e s p n o c).map (fun x => (π x.1, x.2)) =
        reconN law e' (s.map π) p n o c := by
  intro n
  induction n with
  | zero => intro p o c; simp [reconN, side.leaf]
  | succ n ih =>
    intro p o c
    simp only [reconN, pair_childrenN law b]
    by_cases h : o < 2 ^ n
    · simp only [h, ↓reduceIte]
      rw [← ih]
      cases reconN (pairLaw law b) e s (childrenN law p (n + 1)).1 n o c with
      | none => simp
      | some x =>
        obtain ⟨d, c1⟩ := x
        by_cases hc : c1 < s.length <;> simp [hc, side.node]
    · simp only [h, ↓reduceIte]
      by_cases hc : c < s.length
      · simp only [hc, ↓reduceDIte, List.length_map]
        rw [← ih]
        cases reconN (pairLaw law b) e s (childrenN law p (n + 1)).2 n (o - 2 ^ n) (c + 1) with
        | none => simp
        | some x => obtain ⟨d, c1⟩ := x; simp [side.node]
      · simp [hc]

theorem side_foldFrom (side : Side law b e π e') (l : List (Both D)) :
    ∀ (k : Nat) (acc : Both D) (i en : Nat), en - i = k →
      (foldFromN (pairLaw law b) l acc i en).map π = foldFromN law (l.map π) (π acc) i en := by
  intro k
  induction k with
  | zero =>
    intro acc i en hk
    rw [foldFromN, foldFromN, if_pos (by omega), if_pos (by omega)]
    rfl
  | succ k ih =>
    intro acc i en hk
    rw [foldFromN, foldFromN, if_neg (by omega), if_neg (by omega)]
    by_cases hi : i < l.length
    · rw [dif_pos hi, dif_pos (by simpa using hi), ih _ _ _ (by omega), side.fold]
      simp
    · rw [dif_neg hi, dif_neg (by simpa using hi)]
      rfl

theorem side_bagBack (side : Side law b e π e') (l : List (Both D)) :
    ∀ (k i : Nat) (h : i < l.length), l.length - i = k →
      π (bagBackN (pairLaw law b) l i h) = bagBackN law (l.map π) i (by simpa using h) := by
  intro k
  induction k with
  | zero => intro i h hk; omega
  | succ k ih =>
    intro i h hk
    rw [bagBackN, bagBackN]
    by_cases hi : i + 1 < l.length
    · rw [dif_pos hi, dif_pos (by simpa using hi), side.fold, ih _ hi (by omega)]
      simp
    · rw [dif_neg hi, dif_neg (by simpa using hi)]
      simp

theorem side_foldPeaks (side : Side law b e π e') (l : List (Both D)) (t : Nat) :
    (foldPeaksN (pairLaw law b) l t).map π = foldPeaksN law (l.map π) t := by
  unfold foldPeaksN
  by_cases hl : l = []
  · simp [hl]
  · have hl' : l.map π ≠ [] := by simpa using hl
    have pos : 0 < l.length := List.length_pos_iff.mpr hl
    have h0 : (l.map π)[0]'(by simpa using pos) = π l[0] := by simp
    simp only [hl, hl', ↓reduceDIte, List.length_map, pair_backwardF law b, h0]
    generalize (if t = 0 then 1 else t) = pre
    by_cases hp : pre > l.length
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      by_cases hb : backwardF law = true
      · simp only [hb, ↓reduceIte]
        rw [← side_foldFrom law side l _ _ 1 _ rfl]
        cases foldFromN (pairLaw law b) l l[0] 1 pre with
        | none => rfl
        | some acc =>
          by_cases h2 : pre < l.length
          · simp [h2, side.fold, side_bagBack law side l _ _ h2 rfl]
          · simp [h2]
      · simp only [hb]
        exact side_foldFrom law side l _ _ 1 _ rfl

end Run

/-! ## What a run over `Pair` records -/

section Trace

variable (law : Lawful H A nodes) {b : Slice Std.U8} {P : Collision D → Prop}

theorem trace_recon (e : Slice Std.U8) (s : List (Both D))
    (hs : ∀ x ∈ s, Sound (Collides law e b) x) :
    ∀ (n : Nat) (p : Std.U64) (o c : Nat) (v : Both D) (c' : Nat),
      reconN (pairLaw law b) e s p n o c = some (v, c') →
      Sound (Collides law e b) v ∧ (Clean law v → e = b) := by
  intro n
  induction n with
  | zero =>
    intro p o c v c' h
    simp only [reconN, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨(pair_leafF law b p e).2.2.1, (pair_leafF law b p e).2.2.2⟩
  | succ n ih =>
    intro p o c v c' h
    simp only [reconN] at h
    split at h
    · split at h
      · cases h
      · rename_i d c1 hrec
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          obtain ⟨hs1, hc1⟩ := ih _ _ _ _ _ hrec
          obtain ⟨_, _, hsound, hclean⟩ := pair_nodeF law b p d s[c1]
          refine ⟨fun c hc => ?_, fun cl => hc1 (hclean cl).1⟩
          rcases hsound c hc with h1 | h1 | h1
          · exact hs1 c h1
          · exact hs _ (List.getElem_mem _) c h1
          · exact h1 e b
        · cases h
    · split at h
      · split at h
        · cases h
        · rename_i hlt d c1 hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          obtain ⟨hs1, hc1⟩ := ih _ _ _ _ _ hrec
          obtain ⟨_, _, hsound, hclean⟩ := pair_nodeF law b p s[c] d
          refine ⟨fun c hc => ?_, fun cl => hc1 (hclean cl).2⟩
          rcases hsound c hc with h1 | h1 | h1
          · exact hs _ (List.getElem_mem _) c h1
          · exact hs1 c h1
          · exact h1 e b
      · cases h

theorem trace_foldFrom (hP : ∀ c, (∀ a b, Collides law a b c) → P c) (l : List (Both D))
    (hl : ∀ x ∈ l, Sound P x) :
    ∀ (k : Nat) (acc : Both D) (i en : Nat) (r : Both D), en - i = k →
      foldFromN (pairLaw law b) l acc i en = some r → Sound P acc →
      Sound P r ∧ (Clean law r → Clean law acc ∧
        ∀ j (h : j < l.length), i ≤ j → j < en → Clean law l[j]) := by
  intro k
  induction k with
  | zero =>
    intro acc i en r hk h hacc
    rw [foldFromN, if_pos (by omega)] at h
    cases h
    exact ⟨hacc, fun cl => ⟨cl, fun j _ _ _ => by omega⟩⟩
  | succ k ih =>
    intro acc i en r hk h hacc
    rw [foldFromN, if_neg (by omega)] at h
    by_cases hi : i < l.length
    · rw [dif_pos hi] at h
      obtain ⟨_, _, hsound, hclean⟩ := pair_foldF law b acc l[i]
      have hnext : Sound P (foldF (pairLaw law b) acc l[i]) := fun c hc => by
        rcases hsound c hc with h1 | h1 | h1
        · exact hacc c h1
        · exact hl _ (List.getElem_mem _) c h1
        · exact hP c h1
      obtain ⟨hr, hcl⟩ := ih _ _ _ _ (by omega) h hnext
      refine ⟨hr, fun cl => ?_⟩
      obtain ⟨c1, c2⟩ := hcl cl
      obtain ⟨ca, cb⟩ := hclean c1
      refine ⟨ca, fun j hj h1 h2 => ?_⟩
      by_cases hji : j = i
      · subst hji; exact cb
      · exact c2 j hj (by omega) h2
    · rw [dif_neg hi] at h
      cases h

theorem trace_bagBack (hP : ∀ c, (∀ a b, Collides law a b c) → P c) (l : List (Both D))
    (hl : ∀ x ∈ l, Sound P x) :
    ∀ (k i : Nat) (h : i < l.length), l.length - i = k →
      Sound P (bagBackN (pairLaw law b) l i h) ∧
        (Clean law (bagBackN (pairLaw law b) l i h) →
          ∀ j (hj : j < l.length), i ≤ j → Clean law l[j]) := by
  intro k
  induction k with
  | zero => intro i h hk; omega
  | succ k ih =>
    intro i h hk
    rw [bagBackN]
    by_cases hi : i + 1 < l.length
    · rw [dif_pos hi]
      obtain ⟨hr, hcl⟩ := ih _ hi (by omega)
      obtain ⟨_, _, hsound, hclean⟩ :=
        pair_foldF law b l[i] (bagBackN (pairLaw law b) l (i + 1) hi)
      refine ⟨fun c hc => ?_, fun cl j hj hij => ?_⟩
      · rcases hsound c hc with h1 | h1 | h1
        · exact hl _ (List.getElem_mem _) c h1
        · exact hr c h1
        · exact hP c h1
      · obtain ⟨ca, cb⟩ := hclean cl
        by_cases hji : j = i
        · subst hji; exact ca
        · exact hcl cb j hj (by omega)
    · rw [dif_neg hi]
      refine ⟨hl _ (List.getElem_mem _), fun cl j hj hij => ?_⟩
      have : j = i := by omega
      subst this
      exact cl

theorem trace_foldPeaks (hP : ∀ c, (∀ a b, Collides law a b c) → P c) (l : List (Both D))
    (hl : ∀ x ∈ l, Sound P x) (t : Nat) (r : Both D)
    (h : foldPeaksN (pairLaw law b) l t = some r) :
    Sound P r ∧ (Clean law r → ∀ x ∈ l, Clean law x) := by
  unfold foldPeaksN at h
  by_cases hnil : l = []
  · simp [hnil] at h
  · have pos : 0 < l.length := List.length_pos_iff.mpr hnil
    simp only [hnil, ↓reduceDIte] at h
    generalize (if t = 0 then 1 else t) = pre at h
    by_cases hp : pre > l.length
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      have h0 : Sound P l[0] := hl _ (List.getElem_mem _)
      have all : (Clean law l[0] ∧ ∀ j (hj : j < l.length), 1 ≤ j → Clean law l[j]) →
          ∀ x ∈ l, Clean law x := by
        rintro ⟨c0, cj⟩ x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        by_cases hj0 : j = 0
        · subst hj0; exact c0
        · exact cj j hj (by omega)
      by_cases hb : backwardF (pairLaw law b) = true
      · simp only [hb, ↓reduceIte] at h
        cases hacc : foldFromN (pairLaw law b) l l[0] 1 pre with
        | none => rw [hacc] at h; cases h
        | some acc =>
          rw [hacc] at h
          obtain ⟨sacc, cacc⟩ := trace_foldFrom law hP l hl _ _ _ _ _ rfl hacc h0
          by_cases h2 : pre < l.length
          · simp only [h2, ↓reduceDIte, Option.some.injEq] at h
            subst h
            obtain ⟨sbag, cbag⟩ := trace_bagBack law hP l hl _ _ h2 rfl
            obtain ⟨_, _, hsound, hclean⟩ :=
              pair_foldF law b acc (bagBackN (pairLaw law b) l pre h2)
            refine ⟨fun c hc => ?_, fun cl => all ?_⟩
            · rcases hsound c hc with h1 | h1 | h1
              · exact sacc c h1
              · exact sbag c h1
              · exact hP c h1
            · obtain ⟨ca, cb⟩ := hclean cl
              obtain ⟨c0, cpre⟩ := cacc ca
              refine ⟨c0, fun j hj h1 => ?_⟩
              by_cases hjp : j < pre
              · exact cpre j hj h1 hjp
              · exact cbag cb j hj (by omega)
          · simp only [h2, ↓reduceDIte, Option.some.injEq] at h
            subst h
            refine ⟨sacc, fun cl => all ?_⟩
            obtain ⟨c0, cpre⟩ := cacc cl
            exact ⟨c0, fun j hj h1 => cpre j hj h1 (by omega)⟩
      · simp only [hb] at h
        obtain ⟨sr, cr⟩ := trace_foldFrom law hP l hl _ _ _ _ _ rfl h h0
        exact ⟨sr, fun cl => all (let ⟨c0, cj⟩ := cr cl; ⟨c0, fun j hj h1 => cj j hj h1 hj⟩)⟩

end Trace

/-! ## Two lists side by side -/

/-- What `both` returns for lists of one length. -/
def zipN (la lb : List D) : List (Both D) := List.zipWith (fun x y => ⟨x, y, .Nothing⟩) la lb

theorem zipN_length (la lb : List D) (len : la.length = lb.length) :
    (zipN la lb).length = la.length := by simp [zipN, len]

theorem zipN_a (la lb : List D) (len : la.length = lb.length) : (zipN la lb).map Both.a = la := by
  apply List.ext_getElem
  · simp [zipN, len]
  · intro i h1 h2; simp [zipN]

theorem zipN_b (la lb : List D) (len : la.length = lb.length) : (zipN la lb).map Both.b = lb := by
  apply List.ext_getElem
  · simp [zipN, len]
  · intro i h1 h2; simp [zipN]

theorem zipN_found (la lb : List D) : ∀ x ∈ zipN la lb, x.found = .Nothing := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp [zipN]

@[step] theorem both_loop.spec (pa pb : Slice D) (out : alloc.vec.Vec (Both D)) (i : Std.Usize)
    (len : pa.length = pb.length) (hi : i.val ≤ pa.length)
    (sofar : out.val = (zipN pa.val pb.val).take i.val) :
    both_loop pa pb out i ⦃ r => r.val = zipN pa.val pb.val ⦄ := by
  have hlen : out.val.length = i.val := by
    rw [sofar, List.length_take, zipN_length _ _ len]; scalar_tac
  unfold both_loop
  step*
  · have lt : i.val < pa.val.length := by scalar_tac
    have ltb : i.val < pb.val.length := by simp only [Slice.length] at len; omega
    rw [out1_post, sofar, i2_post, List.take_add_one]
    simp [zipN, List.getElem?_eq_getElem, lt, ltb, t_post, t1_post]
  · rw [sofar]
    apply List.take_of_length_le
    rw [zipN_length _ _ len]
    scalar_tac
termination_by pa.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem both.spec (C : core.marker.Copy D) (pa pb : Slice D) :
    both C pa pb ⦃ r => (pa.length ≠ pb.length → r = none) ∧
      (pa.length = pb.length → ∃ v, r = some v ∧ v.val = zipN pa.val pb.val) ⦄ := by
  unfold both
  step*
  simp [alloc.vec.Vec.new]

/-! ## Two accepted proofs in one run -/

section Runs

variable (law : Lawful H A nodes)

/-- `reconN` reads one sibling per level. -/
theorem reconN_reads (e : Slice Std.U8) (s : List D) :
    ∀ (n : Nat) (p : Std.U64) (o c : Nat) (d : D) (c' : Nat),
      reconN law e s p n o c = some (d, c') → c' = c + n := by
  intro n
  induction n with
  | zero => intro p o c d c' h; simp only [reconN, Option.some.injEq, Prod.mk.injEq] at h; omega
  | succ n ih =>
    intro p o c d c' h
    simp only [reconN] at h
    split at h
    · split at h
      · cases h
      · rename_i d1 c1 hrec
        have := ih _ _ _ _ _ hrec
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
        · cases h
    · split at h
      · split at h
        · cases h
        · rename_i d1 c1 hrec
          have := ih _ _ _ _ _ hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · cases h

omit law in
theorem peakListN_map {α β : Type _} (f : α → β) (l : element.Layout) (digests : List α)
    (peak : α) : (peakListN l digests peak).map f = peakListN l (digests.map f) (f peak) := by
  simp [peakListN, List.map_take, List.map_drop]

omit law in
theorem peakListN_mem {α : Type _} (l : element.Layout) (digests : List α) (peak x : α)
    (h : x ∈ peakListN l digests peak) : x = peak ∨ x ∈ digests := by
  simp only [peakListN, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))

/-- Two openings of one subtree that `reconN` accepts are one run over `Pair`, whose result
holds both digests, only real collisions, and one if the elements differ and the digests agree. -/
theorem pair_recon {a b : Slice Std.U8} {sa sb : List D} (s : List (Both D))
    (len : sa.length = sb.length) (hs : s = zipN sa sb) {p : Std.U64} {n o c ca cb : Nat}
    {da db : D} (ha : reconN law a sa p n o c = some (da, ca))
    (hb : reconN law b sb p n o c = some (db, cb)) :
    ∃ v, reconN (pairLaw law b) a s p n o c = some (v, ca) ∧ v.a = da ∧ v.b = db ∧
      Sound (Collides law a b) v ∧ (Clean law v → a = b) := by
  have hA := side_recon law (side_a law b a) s n p o c
  have hB := side_recon law (side_b law b a) s n p o c
  rw [hs, zipN_a _ _ len, ha] at hA
  rw [hs, zipN_b _ _ len, hb] at hB
  rw [← hs] at hA hB
  obtain ⟨⟨v, c'⟩, hv, hva⟩ := Option.map_eq_some_iff.mp hA
  rw [hv] at hB
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hva hB
  obtain ⟨rfl, rfl⟩ := hva
  have sound : ∀ x ∈ s, Sound (Collides law a b) x := fun x hx c hc => by
    rw [zipN_found sa sb x (hs ▸ hx)] at hc; cases hc
  exact ⟨v, hv, rfl, hB.1, trace_recon law a s sound _ _ _ _ _ _ hv⟩

/-- Two peak lists of one length that `foldPeaksN` folds are one fold over `Pair`, whose result
holds both digests, only real collisions, and one if the lists differ in bytes and the digests
agree. -/
theorem pair_foldPeaks (b : Slice Std.U8) {la lb : List D} (len : la.length = lb.length)
    {t : Nat} {fa fb : D} (ha : foldPeaksN law la t = some fa)
    (hb : foldPeaksN law lb t = some fb) :
    ∃ v, foldPeaksN (pairLaw law b) (zipN la lb) t = some v ∧ v.a = fa ∧ v.b = fb ∧
      Sound (fun c => ∀ a b, Collides law a b c) v ∧
      (Clean law v → la.map (viewF law) = lb.map (viewF law)) := by
  have hA := side_foldPeaks law (side_a law b b) (zipN la lb) t
  have hB := side_foldPeaks law (side_b law b b) (zipN la lb) t
  rw [zipN_a _ _ len, ha] at hA
  rw [zipN_b _ _ len, hb] at hB
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hA
  rw [hv] at hB
  simp only [Option.map_some, Option.some.injEq] at hB
  have sound : ∀ x ∈ zipN la lb, Sound (fun c => ∀ a b, Collides law a b c) x :=
    fun x hx c hc => by rw [zipN_found la lb x hx] at hc; cases hc
  obtain ⟨hsound, hclean⟩ := trace_foldPeaks law (fun c h => h) _ sound t v hv
  refine ⟨v, hv, rfl, hB, hsound, fun cl => ?_⟩
  have all := hclean cl
  apply List.ext_getElem
  · simp [len]
  · intro i h1 h2
    simp only [List.length_map] at h1 h2
    have hi : i < (zipN la lb).length := by rw [zipN_length _ _ len]; exact h1
    have := (all _ (List.getElem_mem hi)).2
    simpa [zipN] using this

/-- Two accepted proofs of one size at one location have as many digests. -/
theorem accepts_length {a b : Slice Std.U8} {n : Std.U64} {i : Std.Usize} {location : Std.U64}
    {da db : Slice D} {ra rb : D} (acca : Accepts law n i location a da ra)
    (accb : Accepts law n i location b db rb) : da.length = db.length := by
  obtain ⟨l, pka, fa, hl, opa, hfa, rfl⟩ := acca
  obtain ⟨l', pkb, fb, hl', opb, hfb, rfl⟩ := accb
  rw [hl] at hl'
  cases hl'
  have la := reconN_reads law _ _ _ _ _ _ _ _ opa.2.2.2.2
  have lb := reconN_reads law _ _ _ _ _ _ _ _ opb.2.2.2.2
  simp only [Slice.length] at la lb ⊢
  omega

/-- Two accepted proofs of one size at one location are one run of `root_digest` over `Pair`,
whose root holds both roots, only real collisions, and one if the elements differ and the roots
agree. -/
theorem pair_accepts {a b : Slice Std.U8} {n : Std.U64} {i : Std.Usize} {location : Std.U64}
    {da db : Slice D} {ra rb : D} (s : Slice (Both D)) (hs : s.val = zipN da.val db.val)
    (acca : Accepts law n i location a da ra) (accb : Accepts law n i location b db rb) :
    da.length = db.length ∧ ∃ r, Accepts (pairLaw law b) n i location a s r ∧ r.a = ra ∧
      r.b = rb ∧ Sound (Collides law a b) r ∧ (Clean law r → a = b) := by
  obtain ⟨l, pka, fa, hl, opa, hfa, rfl⟩ := acca
  obtain ⟨l', pkb, fb, hl', opb, hfb, rfl⟩ := accb
  rw [hl] at hl'
  cases hl'
  obtain ⟨h64, hstart, hoff, hfit, hra⟩ := opa
  obtain ⟨_, _, _, hfitb, hrb⟩ := opb
  have la := reconN_reads law _ _ _ _ _ _ _ _ hra
  have lb := reconN_reads law _ _ _ _ _ _ _ _ hrb
  have len : da.val.length = db.val.length := by simp only [Slice.length] at la lb; omega
  have slen : s.length = da.length := by
    simp only [Slice.length, hs]; exact zipN_length _ _ len
  refine ⟨len, ?_⟩
  obtain ⟨v, hv, rfl, rfl, vsound, vclean⟩ := pair_recon law s.val len hs hra hrb
  have opens : Opens (pairLaw law b) l location a s v :=
    ⟨h64, hstart, hoff, by rw [slen]; exact hfit, by rw [slen]; exact hv⟩
  have hA := side_foldPeaks law (side_a law b a) (peakListN l s.val v) l.to_fold.val
  have hB := side_foldPeaks law (side_b law b a) (peakListN l s.val v) l.to_fold.val
  rw [peakListN_map, hs, zipN_a _ _ len, hfa] at hA
  rw [peakListN_map, hs, zipN_b _ _ len, hfb] at hB
  rw [← hs] at hA hB
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hA
  rw [hf] at hB
  simp only [Option.map_some, Option.some.injEq] at hB
  subst hB
  have sound : ∀ x ∈ peakListN l s.val v, Sound (Collides law a b) x := fun x hx => by
    rcases peakListN_mem l s.val v x hx with rfl | hx
    · exact vsound
    · intro c hc
      rw [zipN_found da.val db.val x (hs ▸ hx)] at hc
      cases hc
  obtain ⟨fsound, fclean⟩ := trace_foldPeaks law (fun c h => h a b) _ sound _ f hf
  obtain ⟨hca, hcb, csound, cclean⟩ := pair_commitF law b n i f
  refine ⟨commitF (pairLaw law b) n i f,
    ⟨l, v, f, (pair_layoutF law b n i location).trans hl, opens, hf, rfl⟩, hca, hcb,
    fun c hc => ?_, fun cl => ?_⟩
  · rcases csound c hc with h | h
    · exact fsound c h
    · exact h a b
  · exact vclean (fclean (cclean cl) v (by simp [peakListN]))

end Runs

/-! ## The searches -/

section Specs

variable (law : Lawful H A nodes)
include law

/-- `reconstruct.spec` for `Pair`, which `step` cannot find by itself. -/
@[step] theorem pair_reconstruct.spec (b : Slice Std.U8) (p : Std.U64) (height : Std.U32)
    (offset : Std.U64) (e : Slice Std.U8) (s : Slice (Both D)) (cursor : Std.Usize)
    (bound : height.val < 64) (offb : offset.val < 2 ^ height.val) :
    element.reconstruct (PairNodes H A) (⟨nodes, b⟩ : Pair N) p height offset e s cursor ⦃ r =>
      r.map (fun x => (x.1, x.2.val)) =
        reconN (pairLaw law b) e s.val p height.val offset.val cursor.val ⦄ :=
  reconstruct.spec (pairLaw law b) p height offset e s cursor bound offb

/-- `fold_peaks.spec` for `Pair`. -/
@[step] theorem pair_fold_peaks.spec (b : Slice Std.U8) (toFold : Std.Usize)
    (peaks : Slice (Both D)) :
    element.fold_peaks (PairNodes H A) (⟨nodes, b⟩ : Pair N) toFold peaks ⦃ o =>
      o = foldPeaksN (pairLaw law b) peaks.val toFold.val ⦄ :=
  fold_peaks.spec (pairLaw law b) toFold peaks

/-- `root_digest_iff` for `Pair`. -/
@[step] theorem pair_root_digest.spec (b : Slice Std.U8) (n : Std.U64) (i : Std.Usize)
    (location : Std.U64) (e : Slice Std.U8) (digests : Slice (Both D))
    (room : digests.length < Usize.max) :
    element.root_digest (PairNodes H A) (⟨nodes, b⟩ : Pair N) n i location e digests ⦃ r =>
      ∀ root, r = .Ok root ↔
        (location.val < n.val ∧ Accepts (pairLaw law b) n i location e digests root) ⦄ :=
  root_digest_iff (pairLaw law b) n i location e digests room

/-- `extract` returns only real collisions, and finds one when two different elements give the
same digest of a peak through openings that `reconN` accepts in full. -/
@[step] theorem environment.extract.spec (p : Std.U64) (height : Std.U32) (start location : Std.U64)
    (a : Slice Std.U8) (pa : Slice D) (b : Slice Std.U8) (pb : Slice D) :
    extract H A nodes p height start location a pa b pb ⦃ r =>
      (∀ c, r = some c → Collides law a b c) ∧
      (a ≠ b → height.val < 64 → start.val ≤ location.val →
        location.val - start.val < 2 ^ height.val →
        ∀ d e, reconN law a pa.val p height.val (location.val - start.val) 0 = some (d, pa.length) →
          reconN law b pb.val p height.val (location.val - start.val) 0 = some (e, pb.length) →
          viewF law d = viewF law e → r ≠ none) ⦄ := by
  unfold extract
  step*
  · refine ⟨by simp, fun _ _ _ _ d e ra rb _ => ?_⟩
    have la := reconN_reads law _ _ _ _ _ _ _ _ ra
    have lb := reconN_reads law _ _ _ _ _ _ _ _ rb
    have := o_post1 (by simp only [Slice.length] at *; omega)
    simp_all
  all_goals
    have len : pa.length = pb.length := by
      by_contra h
      have := o_post h
      simp_all
    obtain ⟨v, hv, hz⟩ := o_post1 len
    obtain rfl : siblings = v := by simp_all
    have hd : (alloc.vec.Vec.deref siblings).val = zipN pa.val pb.val := by
      simp [alloc.vec.Vec.deref, hz]
    rw [hd] at o1_post
  · refine ⟨by simp, fun _ _ _ _ d e ra rb _ => ?_⟩
    rw [← i_post] at ra rb
    obtain ⟨w, hw, _⟩ := pair_recon law _ len rfl ra rb
    rw [hw, ‹o1 = none›] at o1_post
    simp at o1_post
  · obtain ⟨peak, c⟩ := p
    subst ‹o1 = some (peak, c)›
    simp only [Option.map_some] at o1_post
    step*
    have tr := trace_recon law a (zipN pa.val pb.val)
      (fun x hx c hc => by rw [zipN_found _ _ x hx] at hc; cases hc) _ _ _ _ _ _ o1_post.symm
    refine ⟨fun c hc => tr.1 c ?_, fun differ _ _ _ d e ra rb same => ?_⟩
    · cases hf : peak.found <;> simp_all
    · rw [← i_post] at ra rb
      obtain ⟨w, hw, rfl, rfl, _, _⟩ := pair_recon law _ len rfl ra rb
      rw [hw] at o1_post
      obtain rfl : w = peak := by simp_all
      intro hnone
      apply differ
      apply tr.2
      refine ⟨?_, same⟩
      cases hf : w.found <;> simp_all

/-- `fold_both` folds two peak lists of equal length as `fold_peaks` does, when it folds
both, and finds a collision if the lists differ in bytes and the folds agree. -/
theorem fold_both.spec (toFold : Std.Usize) (pa pb : Slice D) (fa fb : D)
    (len : pa.length = pb.length)
    (ha : foldPeaksN law pa.val toFold.val = some fa)
    (hb : foldPeaksN law pb.val toFold.val = some fb) :
    fold_both H A nodes toFold pa pb ⦃ r => ∃ found, r = some found ∧
      (∀ c, found = some c → ∀ a b, Collides law a b c) ∧
      (pa.val.map (viewF law) ≠ pb.val.map (viewF law) → viewF law fa = viewF law fb →
        found ≠ none) ⦄ := by
  unfold fold_both
  step*
  all_goals
    obtain ⟨v, hv, hz⟩ := o_post1 len
    obtain rfl : peaks = v := by simp_all
    have hd : (alloc.vec.Vec.deref peaks).val = zipN pa.val pb.val := by
      simp [alloc.vec.Vec.deref, hz]
    rw [hd] at o1_post
    obtain ⟨w, hw, rfl, rfl, wsound, wclean⟩ := pair_foldPeaks law s len ha hb
    rw [hw] at o1_post
  · simp_all
  · obtain rfl : folded = w := by simp_all
    refine ⟨o2, rfl, fun c hc a b => wsound c (by cases hf : folded.found <;> simp_all) a b,
      fun hne same hnone => hne (wclean ⟨by cases hf : folded.found <;> simp_all, same⟩)⟩

/-- `extract_root` finds a collision for two proofs that differ in the element or the size and
are accepted with roots of the same bytes. -/
@[step] theorem extract_root.spec (la : Std.U64) (a : Slice Std.U8) (na : Std.U64)
    (ia : Std.Usize) (da : Slice D) (lb : Std.U64) (b : Slice Std.U8) (nb : Std.U64)
    (ib : Std.Usize) (db : Slice D) (rooma : da.length < Usize.max)
    (roomb : db.length < Usize.max) :
    extract_root H A nodes la a na ia da lb b nb ib db ⦃ r =>
      ((a ≠ b ∧ la = lb) ∨ na ≠ nb ∨ ia ≠ ib) → ∀ ra rb,
        la.val < na.val → Accepts law na ia la a da ra →
        lb.val < nb.val → Accepts law nb ib lb b db rb →
        viewF law ra = viewF law rb → ∃ c, r = some c ∧ Collides law a b c ⦄ := by
  unfold extract_root
  by_cases sizes : na = nb ∧ ia = ib
  · obtain ⟨rfl, rfl⟩ := sizes
    simp only [↓reduceIte]
    by_cases hloc : la = lb
    swap
    · have : (la != lb) = true := by simpa using hloc
      simp only [this, ↓reduceIte, Std.WP.spec_ok]
      intro differ
      simp_all
    subst hloc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hlen : ∀ digests : alloc.vec.Vec (Both D), da.length = db.length →
        (da.length = db.length → ∃ v, some digests = some v ∧ v.val = zipN da.val db.val) →
        (alloc.vec.Vec.deref digests).val = zipN da.val db.val := fun digests len h => by
      obtain ⟨v, hv, hz⟩ := h len
      cases hv
      simp [alloc.vec.Vec.deref, hz]
    step
    split
    · simp only [Std.WP.spec_ok]
      intro differ ra rb hla acca hlb accb same_root
      have := o_post1 (accepts_length law acca accb)
      simp_all
    · rename_i _ digests
      have len : da.length = db.length := by
        by_contra h
        have := o_post h
        simp_all
      have hs := hlen digests len o_post1
      have room : (alloc.vec.Vec.deref digests).length < Usize.max := by
        simp only [Slice.length, hs, zipN_length _ _ len]
        exact rooma
      step
      split
      · rename_i _ root
        have key := r_post
        clear r_post
        step
        have differ := r_post1
        have hla := r_post2
        have acca := r_post3
        have accb := r_post5
        have same_root := r_post6
        obtain ⟨_, R, hacc, rfl, rfl, sound, clean⟩ := pair_accepts law _ hs acca accb
        have := (key R).mpr ⟨hla, hacc⟩
        simp only [core.result.Result.Ok.injEq] at this
        subst this
        have differ : a ≠ b := by simpa using differ
        cases hf : root.found with
        | Nothing => exact absurd (clean ⟨hf, same_root⟩) differ
        | Collision c => exact ⟨c, by simp_all, sound c hf⟩
      · simp only [Std.WP.spec_ok]
        intro differ ra rb hla acca hlb accb same_root
        obtain ⟨_, R, hacc, _⟩ := pair_accepts law _ hs acca accb
        have := (r_post R).mpr ⟨hla, hacc⟩
        simp_all
  · have key : (do
        let r ← element.root_folded H nodes na ia la a da
        match r with
        | core.result.Result.Ok folded =>
          let r1 ← element.root_folded H nodes nb ib lb b db
          match r1 with
          | core.result.Result.Ok folded1 =>
            ok (some (Collision.Commit na ia folded nb ib folded1))
          | core.result.Result.Err _ => ok none
        | core.result.Result.Err _ => ok none) ⦃ r =>
        ((a ≠ b ∧ la = lb) ∨ na ≠ nb ∨ ia ≠ ib) → ∀ ra rb,
          la.val < na.val → Accepts law na ia la a da ra →
          lb.val < nb.val → Accepts law nb ib lb b db rb →
          viewF law ra = viewF law rb → ∃ c, r = some c ∧ Collides law a b c ⦄ := by
      step*
      all_goals
        intro differ ra rb hla acca hlb accb same_root
        obtain ⟨fa, hfa, rfl⟩ := (accepts_iff law).mp acca
        obtain ⟨fb, hfb, rfl⟩ := (accepts_iff law).mp accb
        have ea := (r_post fa).mpr ⟨hla, hfa⟩
      · have eb := (r1_post fb).mpr ⟨hlb, hfb⟩
        simp only [‹r = core.result.Result.Ok folded›, core.result.Result.Ok.injEq] at ea
        simp only [‹r1 = core.result.Result.Ok folded1›, core.result.Result.Ok.injEq] at eb
        subst ea eb
        refine ⟨_, rfl, fun h => sizes ⟨h.1, h.2.1⟩, same_root⟩
      · have eb := (r1_post fb).mpr ⟨hlb, hfb⟩
        simp_all
      · simp_all
    by_cases hn : na = nb
    · have hi : ¬ia = ib := fun h => sizes ⟨hn, h⟩
      simp only [hn, hi, ↓reduceIte] at key ⊢
      exact key
    · simp only [hn, ↓reduceIte]
      exact key

end Specs

end commonware_verification_merkle.formal
