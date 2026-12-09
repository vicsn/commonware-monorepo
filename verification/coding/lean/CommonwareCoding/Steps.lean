module

public import CommonwareCoding.Collect

/-! # The steps of decode

What the loops of `decode`, `reencode`, `reconstruct` and `verify_commitment` of `rules.rs`
compute on the model, in terms of the shard each position holds. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.steps
open collect

/-- The shard `slots` assigns to position `i`. -/
def sv (L : List CS) (slots : List (Option Std.Usize)) (i : Nat) : Option CS :=
  match slots[i]? with
  | some (some p) => L[p.val]?
  | _ => none

/-- The provided originals, as positions and shards. -/
def prov (L : List CS) (slots : List (Option Std.Usize)) (k : Nat) : List (Nat × Shard) :=
  (List.range k).filterMap (fun i => (sv L slots i).map (fun c => (i, c.shard)))

theorem prov_succ (L : List CS) (slots : List (Option Std.Usize)) (i : Nat) :
    prov L slots (i + 1) = prov L slots i ++ ((sv L slots i).map (fun c => (i, c.shard))).toList := by
  simp only [prov, List.range_succ, List.filterMap_append]
  cases h : sv L slots i <;> simp [h]

theorem prov_length (L : List CS) (slots : List (Option Std.Usize)) (i : Nat) :
    (prov L slots i).length ≤ i := by
  induction i with
  | zero => simp [prov]
  | succ i ih =>
    rw [prov_succ, List.length_append]
    cases sv L slots i <;> simp <;> omega

theorem decode_loop_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (chunks : Slice CS) (k : Std.Usize)
    (slots : alloc.vec.Vec (Option Std.Usize)) (provided : alloc.vec.Vec (Std.Usize × Shard))
    (i : Std.Usize) (hk : k.val ≤ slots.length) (hik : i.val ≤ k.val)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hp : provided.val.map (fun q => (q.1.val, q.2)) = prov chunks.val slots.val i.val) :
    rules.decode_loop (MB hi ci) chunks k slots provided i ⦃ r =>
      r.val.map (fun q => (q.1.val, q.2)) = prov chunks.val slots.val k.val ⦄ := by
  unfold rules.decode_loop
  step*
  have hil : i.val < slots.length := by scalar_tac
  have hpl : provided.length ≤ i.val := by
    have := congrArg List.length hp
    simp only [List.length_map] at this
    have := prov_length chunks.val slots.val i.val
    simp only [alloc.vec.Vec.length]; omega
  cases slot with
  | none =>
    simp only []
    step*
    all_goals try scalar_tac
    rw [i1_post, prov_succ, ← hp]
    simp [sv, List.getElem?_eq_getElem hil, ← slot_post]
  | some c =>
    have hc : c.val < chunks.length := hok i.val hil c slot_post.symm
    simp only []
    step*
    all_goals try scalar_tac
    rw [i1_post, prov_succ, ← hp]
    rw [provided1_post, List.map_append]
    subst_vars
    simp [sv, List.getElem?_eq_getElem hil, ← slot_post, List.getElem?_eq_getElem hc]
termination_by k.val - i.val
decreasing_by all_goals scalar_tac

/-- The digests the checked shards provide for the first `n` positions. -/
def knownL (L : List CS) (slots : List (Option Std.Usize)) (n : Nat) : List (Option Digest) :=
  (List.range n).map (fun i => (sv L slots i).map (fun c => c.digest))

theorem slice_index_ok {α : Type _} (v : Slice α) (i : Std.Usize) (h : i.val < v.length) :
    v.index_usize i = ok (v.val[i.val]'h) := by
  simp [Slice.index_usize, h]

theorem reencode_loop0_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (k : Std.Usize) (provided : Slice (Std.Usize × Shard))
    (word : alloc.vec.Vec Shard) (i : Std.Usize) (hk : k.val ≤ provided.length)
    (hik : i.val ≤ k.val) (hw : word.val = (provided.val.take i.val).map (fun q => q.2)) :
    rules.reencode_loop0 (MB hi ci) k provided word i ⦃ r =>
      r.val = (provided.val.take k.val).map (fun q => q.2) ⦄ := by
  unfold rules.reencode_loop0
  split
  · rw [slice_index_ok provided i (by scalar_tac)]
    have hil : i.val < provided.length := by scalar_tac
    generalize hx : provided.val[i.val] = x
    rcases x with ⟨a, t⟩
    simp only []
    step*
    · rw [hw]; simp; scalar_tac
    · rw [word1_post, hw, i1_post, List.take_add_one, List.getElem?_eq_getElem hil, hx]
      simp [t1_post]
  · have : i.val = k.val := by scalar_tac
    simp [hw, this]
termination_by k.val - i.val
decreasing_by all_goals scalar_tac

theorem known_loop_spec (k m : Std.Usize) (chunks : Slice CS) (slots : Slice (Option Std.Usize))
    (known : alloc.vec.Vec (Option Digest)) (i : Std.Usize)
    (hkm : k.val + m.val ≤ slots.length)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hik : i.val ≤ k.val + m.val) (hw : known.val = knownL chunks.val slots.val i.val) :
    rules.reencode_loop1_loop0 k m chunks slots known i ⦃ r =>
      r.val = knownL chunks.val slots.val (k.val + m.val) ⦄ := by
  unfold rules.reencode_loop1_loop0
  step*
  have hil : i.val < slots.length := by scalar_tac
  have hkl : known.length = i.val := by rw [alloc.vec.Vec.length, hw]; simp [knownL]
  cases slot with
  | none =>
    simp only []
    step*
    · rw [known1_post, hw, i2_post]
      simp [knownL, List.range_succ, sv, List.getElem?_eq_getElem hil, ← slot_post]
  | some c =>
    have hc : c.val < chunks.length := hok i.val hil c slot_post.symm
    simp only []
    step*
    · rw [known1_post, hw, i2_post]
      subst_vars
      simp [knownL, List.range_succ, sv, List.getElem?_eq_getElem hil, ← slot_post,
        List.getElem?_eq_getElem hc]
termination_by k.val + m.val - i.val
decreasing_by all_goals scalar_tac

theorem known0_loop_spec (k : Std.Usize) (chunks : Slice CS) (slots : Slice (Option Std.Usize))
    (known : alloc.vec.Vec (Option Digest)) (i : Std.Usize)
    (hk : k.val ≤ slots.length)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hik : i.val ≤ k.val) (hw : known.val = knownL chunks.val slots.val i.val) :
    rules.reconstruct_loop0 k chunks slots known i ⦃ r =>
      r.val = knownL chunks.val slots.val k.val ⦄ := by
  unfold rules.reconstruct_loop0
  step*
  have hil : i.val < slots.length := by scalar_tac
  have hkl : known.length = i.val := by rw [alloc.vec.Vec.length, hw]; simp [knownL]
  cases slot with
  | none =>
    simp only []
    step*
    · rw [known1_post, hw, i1_post]
      simp [knownL, List.range_succ, sv, List.getElem?_eq_getElem hil, ← slot_post]
  | some c =>
    have hc : c.val < chunks.length := hok i.val hil c slot_post.symm
    simp only []
    step*
    · rw [known1_post, hw, i1_post]
      subst_vars
      simp [knownL, List.range_succ, sv, List.getElem?_eq_getElem hil, ← slot_post,
        List.getElem?_eq_getElem hc]
termination_by k.val - i.val
decreasing_by all_goals scalar_tac

theorem deref_inj (a b : Shard) : alloc.vec.Vec.deref a = alloc.vec.Vec.deref b ↔ a = b := by
  rw [Slice.eq_iff, alloc.vec.Vec.eq_iff]; simp

theorem reencode_loop1_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C) (k m : Std.Usize)
    (chunks : Slice CS) (slots : Slice (Option Std.Usize)) (word recs : alloc.vec.Vec Shard)
    (j : Std.Usize) (hkm : k.val + m.val ≤ slots.length) (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hrec : recs.length = m.val) (hjm : j.val ≤ m.val) (orig : List Shard)
    (horig : orig.length = k.val) (hw : word.val = orig ++ recs.val.take j.val)
    (hcmp : ∀ t < j.val, ∀ c, sv chunks.val slots.val (k.val + t) = some c →
      recs.val[t]? = some c.shard) :
    rules.reencode_loop1 (MB hi ci) model k m chunks slots word recs j ⦃ r => match r with
      | .Ok p => p.1.val = orig ++ recs.val ∧
          (∀ t < m.val, ∀ c, sv chunks.val slots.val (k.val + t) = some c →
            recs.val[t]? = some c.shard) ∧
          p.2.val = knownL chunks.val slots.val (k.val + m.val)
      | .Err e => e = .Inconsistent ∧ ∃ t < m.val, ∃ c,
          sv chunks.val slots.val (k.val + t) = some c ∧ recs.val[t]? ≠ some c.shard ⦄ := by
  unfold rules.reencode_loop1
  have hwl : word.length = k.val + j.val := by
    rw [alloc.vec.Vec.length, hw]; simp [horig]; simp [alloc.vec.Vec.length] at hrec; omega
  step*
  · rw [word1_post, hw, j1_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
    simp [t1_post, t_post]
  · intro t ht c hc
    by_cases htj : t < j.val
    · exact hcmp t htj c hc
    · have : t = j.val := by omega
      subst this
      exfalso
      have hil : i.val < slots.length := by scalar_tac
      have hs : slots.val[i.val]'hil = none := by rw [← slot_post]; assumption
      simp only [sv] at hc
      rw [show k.val + j.val = i.val from i_post.symm, List.getElem?_eq_getElem hil, hs] at hc
      simp at hc
  · have hil : i.val < slots.length := by scalar_tac
    have hs : slots.val[i.val]'hil = some c := by rw [← slot_post]; assumption
    exact hok i.val hil c hs
  · have hil : i.val < slots.length := by scalar_tac
    have hs : slots.val[i.val]'hil = some c := by rw [← slot_post]; assumption
    refine ⟨j.val, by scalar_tac, chunks.val[c.val]'(hok i.val hil c hs), ?_, ?_⟩
    · simp only [sv]
      rw [show k.val + j.val = i.val from i_post.symm, List.getElem?_eq_getElem hil, hs]
      simp
    · have hb : b = true := by assumption
      simp only [b_post, s_post, s1_post, decide_eq_true_eq, ne_eq, deref_inj] at hb
      rw [List.getElem?_eq_getElem (by scalar_tac), ← t_post, ← c1_post]
      intro e; apply hb; injection e with e; rw [e]
  · rw [word1_post, hw, j1_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
    simp [t1_post, t_post]
  · intro t ht cc hc
    by_cases htj : t < j.val
    · exact hcmp t htj cc hc
    · have : t = j.val := by omega
      subst this
      have hil : i.val < slots.length := by scalar_tac
      have hb : ¬ b = true := by assumption
      simp only [b_post, s_post, s1_post, decide_eq_true_eq, ne_eq, deref_inj, not_not] at hb
      have hs : slots.val[i.val]'hil = some c := by rw [← slot_post]; assumption
      simp only [sv] at hc
      rw [show k.val + j.val = i.val from i_post.symm, List.getElem?_eq_getElem hil, hs] at hc
      have hcc : (chunks.val[c.val]?) = some cc := by simpa using hc
      rw [List.getElem?_eq_getElem (by scalar_tac), ← t_post, ← hb, c1_post]
      rw [List.getElem?_eq_getElem (hok i.val hil c hs)] at hcc
      injection hcc with hcc; rw [hcc]
  · have hjm' : j.val = m.val := by scalar_tac
    have hk := known_loop_spec k m chunks slots (alloc.vec.Vec.new _) 0#usize hkm hok (by simp)
      (by simp [knownL])
    apply WP.spec_bind hk
    intro known hknown
    simp only [WP.spec_ok]
    refine ⟨?_, ?_, hknown⟩
    · rw [hw, hjm', ← hrec]; simp [alloc.vec.Vec.length]
    · intro t ht c hc; exact hcmp t (by omega) c hc
termination_by m.val - j.val
decreasing_by all_goals scalar_tac

/-- The provided recovery shards among the first `j`, as positions in their group and shards. -/
def presR (L : List CS) (slots : List (Option Std.Usize)) (k j : Nat) : List (Nat × Shard) :=
  (List.range j).filterMap (fun t => (sv L slots (k + t)).map (fun c => (t, c.shard)))

/-- The digests reconstruct keeps for the first `j` recovery positions: those of the first `keep`
provided ones. -/
def knownR (L : List CS) (slots : List (Option Std.Usize)) (k keep j : Nat) :
    List (Option Digest) :=
  (List.range j).map (fun t => match sv L slots (k + t) with
    | none => none
    | some c => if (presR L slots k t).length < keep then some c.digest else none)

theorem presR_succ (L : List CS) (slots : List (Option Std.Usize)) (k j : Nat) :
    presR L slots k (j + 1) =
      presR L slots k j ++ ((sv L slots (k + j)).map (fun c => (j, c.shard))).toList := by
  simp only [presR, List.range_succ, List.filterMap_append]
  cases h : sv L slots (k + j) <;> simp [h]

theorem presR_length (L : List CS) (slots : List (Option Std.Usize)) (k j : Nat) :
    (presR L slots k j).length ≤ j := by
  induction j with
  | zero => simp [presR]
  | succ j ih => rw [presR_succ, List.length_append]; cases sv L slots (k + j) <;> simp <;> omega

theorem sv_some (L : List CS) (slots : List (Option Std.Usize)) (i : Nat) (c : Std.Usize)
    (hil : i < slots.length) (h : slots[i] = some c) (hc : c.val < L.length) :
    sv L slots i = some L[c.val] := by
  simp [sv, List.getElem?_eq_getElem hil, h, List.getElem?_eq_getElem hc]

theorem sv_none (L : List CS) (slots : List (Option Std.Usize)) (i : Nat)
    (hil : i < slots.length) (h : slots[i] = none) : sv L slots i = none := by
  simp [sv, List.getElem?_eq_getElem hil, h]

theorem reconstruct_loop1_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (k m : Std.Usize)
    (chunks : Slice CS) (slots : Slice (Option Std.Usize)) (keep : Std.Usize)
    (known : alloc.vec.Vec (Option Digest)) (recs : alloc.vec.Vec (Std.Usize × Shard))
    (j : Std.Usize) (hkm : k.val + m.val ≤ slots.length) (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hjm : j.val ≤ m.val) (pre : List (Option Digest)) (hpre : pre.length = k.val)
    (hkn : known.val = pre ++ knownR chunks.val slots.val k.val keep.val j.val)
    (hrc : recs.val.map (fun q => (q.1.val, q.2)) = (presR chunks.val slots.val k.val j.val).take keep.val) :
    rules.reconstruct_loop1 (MB hi ci) k m chunks slots keep known recs j ⦃ r =>
      r.1.val = pre ++ knownR chunks.val slots.val k.val keep.val m.val ∧
      r.2.val.map (fun q => (q.1.val, q.2)) = (presR chunks.val slots.val k.val m.val).take keep.val ⦄ := by
  unfold rules.reconstruct_loop1
  have hknl : known.length = k.val + j.val := by
    rw [alloc.vec.Vec.length, hkn]; simp [knownR, hpre]
  have hrcl : recs.length = min (presR chunks.val slots.val k.val j.val).length keep.val := by
    have := congrArg List.length hrc; simp at this; simp [alloc.vec.Vec.length, this]; omega
  have hpl := presR_length chunks.val slots.val k.val j.val
  step*
  have hil : i.val < slots.length := by scalar_tac
  cases slot with
  | none =>
    have hsv : sv chunks.val slots.val (k.val + j.val) = none := by
      rw [show k.val + j.val = i.val by scalar_tac]; exact sv_none _ _ _ hil slot_post.symm
    simp only []
    step*
    · rw [x_post, hkn, j1_post]
      simp [knownR, List.range_succ, hsv]
    · rw [hrc, j1_post, presR_succ, hsv]; simp
  | some c =>
    have hc : c.val < chunks.length := hok i.val hil c slot_post.symm
    have hsv : sv chunks.val slots.val (k.val + j.val) = some chunks.val[c.val] := by
      rw [show k.val + j.val = i.val by scalar_tac]; exact sv_some _ _ _ c hil slot_post.symm hc
    simp only []
    split
    · rename_i hlt
      have hlt' : (presR chunks.val slots.val k.val j.val).length < keep.val := by
        have : recs.length < keep.val := by scalar_tac
        omega
      step*
      · rename_i ch hch _ _ _ _ _ _ _
        subst hch
        rw [x_post, hkn, j1_post]
        simp [knownR, List.range_succ, hsv, hlt']
      · rename_i ch hch sc _ hsc sh _ hrcs _
        subst hch hsc
        rw [hrcs, List.map_append, hrc, j1_post, presR_succ, hsv]
        simp only [Option.map_some, Option.toList_some]
        rw [List.take_of_length_le (show (presR chunks.val slots.val k.val j.val).length ≤ keep.val by omega),
          List.take_of_length_le (by simp; omega)]
        simp
    · rename_i hge
      have hge' : keep.val ≤ (presR chunks.val slots.val k.val j.val).length := by
        have : ¬ recs.length < keep.val := by scalar_tac
        omega
      step*
      · rw [x_post, hkn, j1_post]
        simp [knownR, List.range_succ, hsv]; omega
      · rw [hrc, j1_post, presR_succ, hsv]
        simp [List.take_append_of_le_length hge']
termination_by m.val - j.val
decreasing_by all_goals scalar_tac

/-- The shards of `ws` whose digest `ks` does not provide. -/
def missingL (ws : List Shard) (ks : List (Option Digest)) : List Shard :=
  (ws.zip ks).filterMap (fun p => if p.2.isNone then some p.1 else none)

/-- The digest of each position: the provided one, or `g` of its shard. -/
def fill (g : Shard → Digest) (ws : List Shard) (ks : List (Option Digest)) : List Digest :=
  List.zipWith (fun w k => k.getD (g w)) ws ks

theorem missingL_length (ws : List Shard) (ks : List (Option Digest)) (h : ks.length ≤ ws.length) :
    (missingL ws ks).length = (ks.filter (fun k => k.isNone)).length := by
  induction ks generalizing ws with
  | nil => simp [missingL]
  | cons k ks ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      have := ih ws h
      cases k <;> simp_all [missingL, List.filter_cons]

theorem missingL_append (a b : List Shard) (c d : List (Option Digest)) (h : a.length = c.length) :
    missingL (a ++ b) (c ++ d) = missingL a c ++ missingL b d := by
  simp [missingL, List.zip_append h, List.filterMap_append]

theorem missingL_split (ws : List Shard) (ks : List (Option Digest)) (i : Nat)
    (hi : i ≤ ks.length) (hl : ks.length ≤ ws.length) :
    missingL ws ks = missingL (ws.take i) (ks.take i) ++ missingL (ws.drop i) (ks.drop i) := by
  conv_lhs => rw [← List.take_append_drop i ws, ← List.take_append_drop i ks]
  exact missingL_append _ _ _ _ (by simp; omega)

theorem missingL_get (ws : List Shard) (ks : List (Option Digest)) (i : Nat)
    (hi : i < ks.length) (hl : ks.length ≤ ws.length) (hn : ks[i] = none) :
    (missingL ws ks)[((ks.take i).filter (fun k => k.isNone)).length]? = ws[i]? := by
  rw [missingL_split ws ks i (by omega) hl]
  rw [List.getElem?_append_right (by rw [missingL_length _ _ (by simp; omega)])]
  rw [missingL_length _ _ (by simp; omega), Nat.sub_self]
  have hw : ws.drop i = ws[i]'(by omega) :: ws.drop (i + 1) := List.drop_eq_getElem_cons _
  have hk : ks.drop i = ks[i] :: ks.drop (i + 1) := List.drop_eq_getElem_cons _
  simp only [missingL]
  rw [hw, hk, List.zip_cons_cons, List.filterMap_cons]
  simp [hn]

theorem fill_succ (g : Shard → Digest) (ws : List Shard) (ks : List (Option Digest)) (i : Nat)
    (hi : i < ks.length) (hl : ks.length ≤ ws.length) :
    fill g (ws.take (i + 1)) (ks.take (i + 1)) =
      fill g (ws.take i) (ks.take i) ++ [(ks[i]).getD (g (ws[i]'(by omega)))] := by
  unfold fill
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega : i < ws.length),
    List.getElem?_eq_getElem hi, List.zipWith_append (by simp; omega)]
  simp

theorem verify_loop0_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (word : Slice Shard) (known : Slice (Option Digest))
    (missing : alloc.vec.Vec Shard) (i : Std.Usize) (hl : known.length ≤ word.length)
    (hik : i.val ≤ known.length)
    (hm : missing.val = missingL (word.val.take i.val) (known.val.take i.val)) :
    rules.verify_commitment_loop0 (MB hi ci) word known missing i ⦃ r =>
      r.val = missingL word.val known.val ⦄ := by
  unfold rules.verify_commitment_loop0
  have hl' : known.val.length ≤ word.val.length := hl
  have hik' : i.val ≤ known.val.length := hik
  step*
  · have hil : i.val < known.length := by scalar_tac
    have hml : missing.length ≤ i.val := by
      rw [alloc.vec.Vec.length, hm, missingL_length _ _ (by simp; omega)]
      exact (List.length_filter_le _ _).trans (by simp)
    cases o with
    | none =>
      simp only []
      step*
      rw [missing1_post, hm, i2_post, List.take_add_one, List.take_add_one,
        List.getElem?_eq_getElem (by omega : i.val < word.length),
        List.getElem?_eq_getElem hil, missingL_append _ _ _ _ (by simp; omega)]
      subst_vars
      simp [missingL, ← o_post]
    | some d =>
      simp only []
      step*
      rw [hm, i2_post, List.take_add_one, List.take_add_one,
        List.getElem?_eq_getElem (by omega : i.val < word.length),
        List.getElem?_eq_getElem hil, missingL_append _ _ _ _ (by simp; omega)]
      simp [missingL, ← o_post]
  · have : i.val = known.length := by scalar_tac
    rw [hm, this, List.take_length]
    rw [missingL_split word.val known.val known.length (by omega) hl]
    simp [missingL]
termination_by known.length - i.val
decreasing_by all_goals scalar_tac

theorem fill_take (g : Shard → Digest) : ∀ (ws : List Shard) (ks : List (Option Digest)),
    fill g (ws.take ks.length) ks = fill g ws ks
  | _, [] => by simp [fill]
  | [], _ :: _ => by simp [fill]
  | w :: ws, k :: ks => by
    have := fill_take g ws ks
    simp only [fill] at this ⊢
    simp [this]

theorem verify_loop1_spec (known : Slice (Option Digest)) (hashed digests : alloc.vec.Vec Digest)
    (next i : Std.Usize) (word : List Shard) (g : Shard → Digest)
    (hl : known.length ≤ word.length) (hik : i.val ≤ known.length)
    (hh : hashed.val = (missingL word known.val).map g)
    (hd : digests.val = fill g (word.take i.val) (known.val.take i.val))
    (hn : next.val = ((known.val.take i.val).filter (fun k => k.isNone)).length) :
    rules.verify_commitment_loop1 known hashed digests next i ⦃ r =>
      r.val = fill g word known.val ⦄ := by
  unfold rules.verify_commitment_loop1
  have hik' : i.val ≤ known.val.length := hik
  have hl' : known.val.length ≤ word.length := hl
  step*
  · have hil : i.val < known.val.length := by scalar_tac
    have hdl : digests.length = i.val := by
      rw [alloc.vec.Vec.length, hd]; simp [fill]; omega
    have hnl0 : next.val ≤ i.val := by
      rw [hn]; exact (List.length_filter_le _ _).trans (by simp)
    cases o with
    | none =>
      have hget := missingL_get word known.val i.val hil hl' o_post.symm
      rw [← hn, List.getElem?_eq_getElem (show i.val < word.length by omega)] at hget
      have hnl : next.val < hashed.length := by
        rw [alloc.vec.Vec.length, hh, List.length_map]
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      simp only []
      step*
      · rename_i t _ ht d2 _ hd2 _
        rw [hd2, hd, i2_post, fill_succ g word known.val i.val hil hl', ← o_post]
        simp only [Option.getD_none]
        congr 2
        rw [ht]
        have : hashed.val[next.val]? = some (g (word[i.val]'(by omega))) := by
          rw [hh, List.getElem?_map, hget]; rfl
        rw [List.getElem?_eq_getElem hnl] at this
        injection this
      · rw [x_post, hn, i2_post, List.take_add_one, List.getElem?_eq_getElem hil, ← o_post]
        simp
    | some dg =>
      simp only []
      step*
      · rw [x_post, hd, i2_post, fill_succ g word known.val i.val hil hl', ← o_post]
        simp
      · rw [hn, i2_post, List.take_add_one, List.getElem?_eq_getElem hil, ← o_post]
        simp
  · have : i.val = known.val.length := by scalar_tac
    rw [hd, this, List.take_length, fill_take]
termination_by known.length - i.val
decreasing_by all_goals scalar_tac

end commonware_verification_coding.formal.steps
