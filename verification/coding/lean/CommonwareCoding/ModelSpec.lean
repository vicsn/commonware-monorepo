module

public import CommonwareCoding.Basic

/-! # The model and the harness

What the model's erasure code, hash and the checks of `rules.rs` compute on the model, and what
the harness functions of `formal/environment/harness.rs` return, as functions on lists. Checked;
nothing here is trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.modelspec

/-- A codeword of `n` shards, all of one width. -/
def WF (w : List Shard) (n : Nat) : Prop :=
  w.length = n ∧ ∀ x ∈ w, ∀ y ∈ w, x.length = y.length

/-- Well-formed words of the table that agree on `k` distinct positions are equal. -/
def MDS (words : List (List Shard)) (n k : Nat) : Prop :=
  ∀ a ∈ words, ∀ b ∈ words, WF a n → WF b n →
    ∀ ps : List Nat, ps.Nodup → k ≤ ps.length → (∀ p ∈ ps, p < n ∧ a[p]? = b[p]?) → a = b

/-- The codewords of the model's table. -/
def table {H C : Type _} (model : formal.environment.model.Model H C) : List (List Shard) :=
  model.words.val.map (fun w => w.val)

/-- `w` holds each shard of `ps` at its position plus `off`. -/
def Through (w : List Shard) (off : Nat) (ps : List (Std.Usize × Shard)) : Prop :=
  ∀ q ∈ ps, w[off + q.1.val]? = some q.2

/-- What `check` returns on the model, given what the hash, `leaves` and `verify` return. -/
def checkP {P : Type _} (f : Slice Std.U8 → Digest) (lv : P → Std.U32)
    (vf : P → Std.U32 → Digest → Digest → Bool) (total : Std.U16) (commitment : Digest)
    (index : Std.U16) (shard : Shard) (sidx : Std.U16) (proof : P) :
    core.result.Result (rules.Checked Digest Shard) (rules.Error Unit) :=
  if total.val ≤ index.val then .Err (.InvalidIndex index)
  else if shard.length = 0 ∨ shard.length % 2 = 1 then .Err (.InvalidShardSize shard.len)
  else if (lv proof).val ≠ total.val then .Err .InvalidProof
  else if sidx ≠ index then .Err (.InvalidIndex sidx)
  else if vf proof (UScalar.cast .U32 index) (f (alloc.vec.Vec.deref shard)) commitment then
    .Ok { root := commitment, shard := shard, index := index, digest := f (alloc.vec.Vec.deref shard) }
  else .Err .InvalidProof


/-! ## Helpers -/

theorem vec_clone' (v : Shard) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v :=
  basic.vec_clone v

theorem vec_vec_clone (v : alloc.vec.Vec Shard) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8) v = ok v := by
  have h := Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU8).clone)
    (s := v.slice) (by intro x _; exact basic.vec_clone x)
  simp only [alloc.vec.CloneVec.clone]
  cases hc : Slice.clone (core.clone.CloneallocvecVec core.clone.CloneU8).clone v.slice <;>
    simp_all
  rename_i h; rw [← h]

theorem u8_eq_ok (x y : Std.U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := by
  by_cases hxy : x = y <;> simp [core.cmp.PartialEqU8, liftFun2, hxy]

theorem vec_eq_ok (a b : Shard) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : a.length = b.length
  · simp only [hl, ite_true]
    refine (basic.allM_zip_eq _ (fun x y => u8_eq_ok x y) a.val b.val hl).trans ?_
    simp [alloc.vec.Vec.eq_iff]
  · simp only [hl, ite_false]
    have : a ≠ b := by intro h; exact hl (by rw [h])
    simp [this]

theorem anyM_zip_ne {α : Type _} [DecidableEq α] (p : α × α → Result Bool)
    (hp : ∀ x y, p (x, y) = ok (decide (x ≠ y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.anyM p (List.zip l1 l2) = ok (decide (l1 ≠ l2))
  | [], [], _ => by simp [List.anyM_nil, pure]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.anyM_cons, hp]
    by_cases hxy : x = y
    · subst hxy
      have := anyM_zip_ne p hp xs ys h
      simp only [ne_eq, not_true_eq_false, decide_false, this]
      simp
    · simp [hxy, pure]

theorem vec_ne_ok (a b : Shard) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  by_cases hl : a.length = b.length
  · simp only [hl, ite_true]
    refine (anyM_zip_ne _ ?_ a.val b.val hl).trans ?_
    · intro x y; by_cases hxy : x = y <;> simp [core.cmp.PartialEqU8, liftFun2, hxy]
    · simp [alloc.vec.Vec.eq_iff]
  · simp only [hl, ite_false]
    have : a ≠ b := by intro h; exact hl (by rw [h])
    simp [this]

theorem eq_of_spec {α : Type _} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m <;> simp_all

theorem ok_of_spec {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all

/-! ## Harness -/

@[step] theorem shards_of_loop.spec {P : Type _} (chunks : Slice (rules.Chunk Shard P))
    (shards : alloc.vec.Vec Shard) (i : Std.Usize) (hi : i.val ≤ chunks.length)
    (room : shards.length + (chunks.length - i.val) ≤ Usize.max) :
    formal.environment.harness.shards_of_loop chunks shards i ⦃ s =>
      s.val = shards.val ++ (chunks.val.drop i.val).map (fun c => c.shard) ⦄ := by
  unfold formal.environment.harness.shards_of_loop
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · rw [s_post, shards1_post, i2_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append, c_post, v_post]
  · have : chunks.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by chunks.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem indices_of_loop.spec {P : Type _} (chunks : Slice (rules.Chunk Shard P))
    (indices : alloc.vec.Vec Std.U16) (i : Std.Usize) (hi : i.val ≤ chunks.length)
    (room : indices.length + (chunks.length - i.val) ≤ Usize.max) :
    formal.environment.harness.indices_of_loop chunks indices i ⦃ s =>
      s.val = indices.val ++ (chunks.val.drop i.val).map (fun c => c.index) ⦄ := by
  unfold formal.environment.harness.indices_of_loop
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · rw [s_post, indices1_post, i2_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append, c_post]
  · have : chunks.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by chunks.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem digests_of_loop.spec {H C : Type _} (hi : formal_hash.Hash H Shard Digest)
    (model : formal.environment.model.Model H C) (f : Slice Std.U8 → Digest)
    (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s))) (shards : Slice Shard)
    (digests : alloc.vec.Vec Digest) (i : Std.Usize) (hi' : i.val ≤ shards.length)
    (room : digests.length + (shards.length - i.val) ≤ Usize.max) :
    formal.environment.harness.digests_of_loop hi model shards digests i ⦃ ds =>
      ds.val = digests.val ++ (shards.val.drop i.val).map (fun x => f (alloc.vec.Vec.deref x)) ⦄ := by
  unfold formal.environment.harness.digests_of_loop
  simp only [hf]
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · rw [ds_post, digests1_post, i2_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append, v_post]
  · have : shards.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by shards.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem hash_many_loop.spec {H C : Type _} (hi : formal_hash.Hash H Shard Digest)
    (model : formal.environment.model.Model H C) (f : Slice Std.U8 → Digest)
    (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s))) (shards : Slice Shard)
    (digests : alloc.vec.Vec Digest) (i : Std.Usize) (hi' : i.val ≤ shards.length)
    (room : digests.length + (shards.length - i.val) ≤ Usize.max) :
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.hash_many_loop
      hi model shards digests i ⦃ ds =>
      ds.val = digests.val ++ (shards.val.drop i.val).map (fun x => f (alloc.vec.Vec.deref x)) ⦄ := by
  unfold formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.hash_many_loop
  simp only [hf]
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · rw [ds_post, digests1_post, i2_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append, v_post]
  · have : shards.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by shards.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem count_index_loop.spec (chunks : Slice (rules.Checked Digest Shard)) (index : Std.U16)
    (count i : Std.Usize) (hi : i.val ≤ chunks.length)
    (room : count.val + (chunks.length - i.val) ≤ Usize.max) :
    formal.environment.harness.count_index_loop chunks index count i ⦃ c =>
      c.val = count.val + ((chunks.val.drop i.val).filter (fun x => x.index = index)).length ⦄ := by
  unfold formal.environment.harness.count_index_loop
  step*
  · have hd := List.drop_eq_getElem_cons (l := chunks.val) (i := i.val) (by scalar_tac)
    subst c_post
    split
    next hx =>
      step*
      rw [c_post, count1_post, i2_post, hd,
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact hx)]
      simp only [List.length_cons]; omega
    next hx =>
      step*
      rw [c_post, i2_post, hd, List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hx)]
  · have : chunks.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by chunks.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem checked_clone (c : rules.Checked Digest Shard) :
    rules.Checked.Insts.CoreCloneClone.clone (core.clone.CloneArray 32#usize core.clone.CloneU8)
      (core.clone.CloneallocvecVec core.clone.CloneU8) c = ok c := by
  unfold rules.Checked.Insts.CoreCloneClone.clone
  have ha : ∀ a : Digest, Array.clone (liftFun1 core.clone.impls.CloneU8.clone) a = ok a := by
    intro a
    have h := core.array.CloneArray.clone_spec (cloneInst := core.clone.CloneU8) a
    simp only [core.array.CloneArray.clone, core.clone.CloneU8] at h
    cases hc : Array.clone (liftFun1 core.clone.impls.CloneU8.clone) a <;> simp_all
  simp [core.clone.CloneArray, core.array.CloneArray.clone, vec_clone', lift, ha]

theorem u16_eq_ok (x y : Std.U16) : core.cmp.PartialEqU16.eq x y = ok (decide (x = y)) := by
  by_cases hxy : x = y <;> simp [core.cmp.PartialEqU16, liftFun2, hxy]

theorem usize_eq_ok (x y : Std.Usize) : core.cmp.PartialEqUsize.eq x y = ok (decide (x = y)) := by
  by_cases hxy : x = y <;> simp [core.cmp.PartialEqUsize, liftFun2, hxy]

theorem absent_from_loop.spec {T : Type _} [DecidableEq T] (inst : core.cmp.PartialEq T T)
    (hinst : ∀ x y, inst.eq x y = ok (decide (x = y))) (values : Slice T) (value : T)
    (j : Std.Usize) (hj : j.val ≤ values.length) :
    formal.environment.harness.absent_from_loop inst values value j ⦃ b =>
      (b = true ↔ value ∉ values.val.drop j.val) ⦄ := by
  unfold formal.environment.harness.absent_from_loop
  simp only [hinst]
  step*
  · have hd := List.drop_eq_getElem_cons (l := values.val) (i := j.val) (by scalar_tac)
    simp_all
  · have hd := List.drop_eq_getElem_cons (l := values.val) (i := j.val) (by scalar_tac)
    rw [b_post, j1_post, hd]
    simp only [List.mem_cons, not_or]
    constructor
    · intro h; exact ⟨fun e => by simp_all, h⟩
    · intro h; exact h.2
  · have : values.val.length ≤ j.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by values.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem absent_from_u16.spec (values : Slice Std.U16) (value : Std.U16)
    (j : Std.Usize) (hj : j.val ≤ values.length) :
    formal.environment.harness.absent_from core.cmp.PartialEqU16 values j value ⦃ b =>
      (b = true ↔ value ∉ values.val.drop j.val) ⦄ :=
  absent_from_loop.spec _ u16_eq_ok values value j hj

@[step] theorem absent_from_usize.spec (values : Slice Std.Usize) (value : Std.Usize)
    (j : Std.Usize) (hj : j.val ≤ values.length) :
    formal.environment.harness.absent_from core.cmp.PartialEqUsize values j value ⦃ b =>
      (b = true ↔ value ∉ values.val.drop j.val) ⦄ :=
  absent_from_loop.spec _ usize_eq_ok values value j hj

@[step] theorem distinct_loop.spec (indices : Slice Std.U16) (i : Std.Usize)
    (hi : i.val ≤ indices.length) :
    formal.environment.harness.distinct_loop indices i ⦃ b => (b = true ↔ (indices.val.drop i.val).Nodup) ⦄ := by
  unfold formal.environment.harness.distinct_loop
  step*
  all_goals first
    | (have : indices.val.length ≤ i.val := by scalar_tac
       simp [List.drop_of_length_le this])
    | (rw [List.drop_eq_getElem_cons (l := indices.val) (i := i.val) (by scalar_tac),
         List.nodup_cons]
       simp_all)
termination_by indices.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem permutation_loop.spec (order : Slice Std.Usize) (len i : Std.Usize)
    (hlen : order.length = len.val) (_hi : i.val ≤ len.val) :
    formal.environment.harness.permutation_loop order len i ⦃ b => b = true →
      (∀ x ∈ order.val.drop i.val, x.val < len.val) ∧ (order.val.drop i.val).Nodup ⦄ := by
  unfold formal.environment.harness.permutation_loop
  step*
  all_goals first
    | (have : order.val.length ≤ i.val := by scalar_tac
       simp [List.drop_of_length_le this])
    | (rw [List.drop_eq_getElem_cons (l := order.val) (i := i.val) (by scalar_tac),
         List.forall_mem_cons, List.nodup_cons]
       simp_all)
termination_by len.val - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem reorder_loop.spec (chunks : Slice (rules.Checked Digest Shard))
    (order : Slice Std.Usize) (reordered : alloc.vec.Vec (rules.Checked Digest Shard))
    (i : Std.Usize) (hi : i.val ≤ order.length) (h : ∀ x ∈ order.val, x.val < chunks.length)
    (room : reordered.length + (order.length - i.val) ≤ Usize.max) :
    formal.environment.harness.reorder_loop chunks order reordered i ⦃ r =>
      r.val.map some = reordered.val.map some ++
        (order.val.drop i.val).map (fun o => chunks.val[o.val]?) ⦄ := by
  unfold formal.environment.harness.reorder_loop
  simp only [checked_clone]
  step*
  · rw [i2_post]; exact h _ (List.getElem_mem _)
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · have hd := List.drop_eq_getElem_cons (l := order.val) (i := i.val) (by scalar_tac)
    have hb : order.val[i.val].val < chunks.val.length := h _ (List.getElem_mem _)
    subst c1_post i2_post
    rw [r_post, reordered1_post, i3_post, hd, List.map_cons]
    simp [hb]
  · have : order.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by order.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

/-! ## The model's table -/

theorem take_eq_iff {α : Type _} (v o : List α) (k : Nat) (h : o.length = k) :
    v.take k = o ↔ ∀ j < k, v[j]? = o[j]? := by
  constructor
  · rintro rfl j hj; simp [List.getElem?_take, hj]
  · intro H; apply List.ext_getElem?; intro j
    by_cases hj : j < k
    · simp [List.getElem?_take, hj, H j hj]
    · simp only [List.getElem?_take, hj, ite_false]
      rw [List.getElem?_eq_none (by omega)]

@[step] theorem well_formed_loop.spec (word : Slice Shard) (n i : Std.Usize)
    (hlen : word.length = n.val) (hi : i.val ≤ n.val) :
    formal.environment.model.code.well_formed_loop word n i ⦃ b => (b = true ↔
      ∀ x ∈ word.val.drop i.val, ∀ y ∈ word.val.head?, x.length = y.length) ⦄ := by
  unfold formal.environment.model.code.well_formed_loop
  step*
  · have hne := ‹(v.len != v1.len) = true›
    have h0 : 0 < word.val.length := by scalar_tac
    have hh : word.val.head? = some (word.val[0]'h0) := by rw [List.head?_eq_getElem?]; simp [h0]
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, alloc.vec.Vec.len_val] at hne
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), hh]
    simp only [Bool.false_eq_true, false_iff, List.forall_mem_cons, Option.mem_def,
      Option.some.injEq, forall_eq', not_and]
    intro h; exact absurd (by rw [v_post, v1_post]; exact h) hne
  · have hne := ‹¬(v.len != v1.len) = true›
    have h0 : 0 < word.val.length := by scalar_tac
    have hh : word.val.head? = some (word.val[0]'h0) := by rw [List.head?_eq_getElem?]; simp [h0]
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, alloc.vec.Vec.len_val,
      Decidable.not_not, Bool.not_eq_true, bne_eq_false_iff_eq] at hne
    rw [b_post, i3_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), hh]
    simp only [List.forall_mem_cons, Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · intro h; exact ⟨by rw [← v_post, ← v1_post]; exact hne, h⟩
    · intro h; exact h.2
  · have : word.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by n.val - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem well_formed.spec (word : Slice Shard) (n : Std.Usize) :
    formal.environment.model.code.well_formed word n ⦃ b => (b = true ↔ WF word.val n.val) ⦄ := by
  unfold formal.environment.model.code.well_formed
  step*
  · have hne := ‹(word.len != n) = true›
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, Slice.len_val] at hne
    simp only [Bool.false_eq_true, false_iff, WF, not_and]
    intro h; exact absurd h hne
  · have he := ‹¬(word.len != n) = true›
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, Slice.len_val, Decidable.not_not,
      Bool.not_eq_true, bne_eq_false_iff_eq] at he
    rw [b_post]
    simp only [List.drop_zero, WF]
    constructor
    · intro h
      refine ⟨he, fun x hx y hy => ?_⟩
      obtain ⟨z, hz⟩ : ∃ z, word.val.head? = some z := by
        cases hw : word.val with
        | nil => rw [hw] at hx; simp at hx
        | cons a t => exact ⟨a, rfl⟩
      rw [h x hx z hz, h y hy z hz]
    · intro h x hx y hy
      exact h.2 x hx y (List.mem_of_mem_head? hy)

@[step] theorem starts_with_loop.spec (word originals : Slice Shard) (i : Std.Usize)
    (hle : originals.length ≤ word.length) (hi : i.val ≤ originals.length) :
    formal.environment.model.code.starts_with_loop word originals i ⦃ b => (b = true ↔
      ∀ j, i.val ≤ j → j < originals.length → word.val[j]? = originals.val[j]?) ⦄ := by
  unfold formal.environment.model.code.starts_with_loop
  simp only [vec_ne_ok]
  step*
  · have hw : word.val[i.val]? = some v := by
      rw [v_post, List.getElem?_eq_getElem (by scalar_tac)]
    have ho : originals.val[i.val]? = some v1 := by
      rw [v1_post, List.getElem?_eq_getElem (by scalar_tac)]
    have hne : v ≠ v1 := by simpa using ‹decide (v ≠ v1) = true›
    simp only [Bool.false_eq_true, false_iff, not_forall]
    exact ⟨i.val, le_refl _, by scalar_tac, by rw [hw, ho]; simpa using hne⟩
  · have hw : word.val[i.val]? = some v := by
      rw [v_post, List.getElem?_eq_getElem (by scalar_tac)]
    have ho : originals.val[i.val]? = some v1 := by
      rw [v1_post, List.getElem?_eq_getElem (by scalar_tac)]
    have he : v = v1 := by simpa using ‹¬decide (v ≠ v1) = true›
    rw [b_post, i2_post]
    constructor
    · intro h j hj hjl
      by_cases hji : j = i.val
      · subst hji; rw [hw, ho, he]
      · exact h j (by omega) hjl
    · intro h j hj hjl; exact h j (by omega) hjl
termination_by originals.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem shards_from_loop.spec (word : Slice Shard) (shards : alloc.vec.Vec Shard)
    (i : Std.Usize) (room : shards.length + (word.length - i.val) ≤ Usize.max) :
    formal.environment.model.code.shards_from_loop word shards i ⦃ r =>
      r.val = shards.val ++ word.val.drop i.val ⦄ := by
  unfold formal.environment.model.code.shards_from_loop
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · rw [r_post, shards1_post, i2_post, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac),
      v1_post, v_post]
    simp
  · have : word.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by word.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem passes_through_loop.spec (word : Slice Shard) (off : Std.Usize)
    (shards : Slice (Std.Usize × Shard)) (i : Std.Usize)
    (hoff : ∀ q ∈ shards.val, off.val + q.1.val ≤ Usize.max) (hi : i.val ≤ shards.length) :
    formal.environment.model.code.passes_through_loop word off shards i ⦃ b => (b = true ↔
      Through word.val off.val (shards.val.drop i.val)) ⦄ := by
  unfold formal.environment.model.code.passes_through_loop
  simp only [vec_ne_ok]
  step*
  · have hq := hoff _ (List.getElem_mem (l := shards.val) (n := i.val) (by scalar_tac))
    rw [← i2_post] at hq; exact hq
  · have hd := List.drop_eq_getElem_cons (l := shards.val) (i := i.val) (by scalar_tac)
    simp only [Bool.false_eq_true, false_iff, Through, hd, List.forall_mem_cons, not_and]
    intro h; rw [← i2_post] at h
    have : word.val.length ≤ off.val + i2.val := by scalar_tac
    rw [List.getElem?_eq_none this] at h; simp at h
  · have hd := List.drop_eq_getElem_cons (l := shards.val) (i := i.val) (by scalar_tac)
    have hw : word.val[off.val + i2.val]? = some v1 := by
      rw [v1_post, List.getElem?_eq_getElem (by scalar_tac)]; simp [position_post]
    have hne : v1 ≠ v := by simpa using ‹decide (v1 ≠ v) = true›
    simp only [Bool.false_eq_true, false_iff, Through, hd, List.forall_mem_cons, not_and]
    intro h; rw [← i2_post, hw] at h; simp at h; exact absurd h hne
  · have hd := List.drop_eq_getElem_cons (l := shards.val) (i := i.val) (by scalar_tac)
    have hw : word.val[off.val + i2.val]? = some v1 := by
      rw [v1_post, List.getElem?_eq_getElem (by scalar_tac)]; simp [position_post]
    have he : v1 = v := by simpa using ‹¬decide (v1 ≠ v) = true›
    rw [b_post, i4_post]
    simp only [Through, hd, List.forall_mem_cons, ← i2_post, hw, he, true_and]
  · have : shards.val.length ≤ i.val := by scalar_tac
    simp [Through, List.drop_of_length_le this]
termination_by shards.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

/-- The number of the first `n` positions at which `a` and `b` agree. -/
def agr (a b : List Shard) (n : Nat) : Nat :=
  ((List.range' 0 n).filter (fun j => a[j]? = b[j]?)).length

@[step] theorem agreements_loop.spec (a b : Slice Shard) (n count i : Std.Usize)
    (ha : n.val ≤ a.length) (hb : n.val ≤ b.length) (hi : i.val ≤ n.val) (hc : count.val ≤ i.val) :
    formal.environment.model.code.agreements_loop a b n count i ⦃ r =>
      r.val = count.val + ((List.range' i.val (n.val - i.val)).filter
        (fun j => a.val[j]? = b.val[j]?)).length ⦄ := by
  unfold formal.environment.model.code.agreements_loop
  simp only [vec_eq_ok]
  step*
  · have hr : List.range' i.val (n.val - i.val) = i.val :: List.range' (i.val + 1) (n.val - (i.val + 1)) := by
      rw [show n.val - i.val = (n.val - (i.val + 1)) + 1 by scalar_tac]; rfl
    have hav : a.val[i.val]? = some v := by rw [v_post, List.getElem?_eq_getElem (by scalar_tac)]
    have hbv : b.val[i.val]? = some v1 := by rw [v1_post, List.getElem?_eq_getElem (by scalar_tac)]
    split
    next hx =>
      have hx' : a.val[i.val]? = b.val[i.val]? := by rw [hav, hbv]; simpa using hx
      step*
      rw [r_post, count1_post, i1_post, hr, List.filter_cons_of_pos (by simpa using hx')]
      simp only [List.length_cons]; omega
    next hx =>
      have hx' : ¬ a.val[i.val]? = b.val[i.val]? := by rw [hav, hbv]; simpa using hx
      step*
      rw [r_post, i1_post, hr, List.filter_cons_of_neg (by simpa using hx')]
  · have : n.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - i.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem determined_loop.spec (words : Slice (alloc.vec.Vec Shard)) (word : Slice Shard)
    (n k b : Std.Usize) (hword : word.length = n.val) (hb : b.val ≤ words.length) :
    formal.environment.model.code.determined_loop words word n k b ⦃ r => r = true →
      ∀ y ∈ words.val.drop b.val, WF y.val n.val → k.val ≤ agr word.val y.val n.val →
        agr word.val y.val n.val = n.val ⦄ := by
  unfold formal.environment.model.code.determined_loop
  step*
  · have := (b1_post.mp ‹b1 = true›).1
    simp only [basic.deref_val] at this
    simp [Slice.length, this]
  all_goals first
    | (intro _ y hy
       have : words.val.length ≤ b.val := by scalar_tac
       simp [List.drop_of_length_le this] at hy)
    | (have hd := List.drop_eq_getElem_cons (l := words.val) (i := b.val) (by scalar_tac)
       rw [hd, List.mem_cons] at r_post2
       rcases r_post2 with hy | hy
       · rw [hy, ← v_post] at r_post3 r_post4 ⊢
         first
           | (exact absurd (b1_post.mpr (by simpa using r_post3)) ‹¬b1 = true›)
           | (have hc : count.val = agr word.val v.val n.val := by
                rw [count_post]; simp [agr, basic.deref_val]
              have hlt : count.val < k.val := by scalar_tac
              omega)
           | (have hc : count.val = agr word.val v.val n.val := by
                rw [count_post]; simp [agr, basic.deref_val]
              have hn : count.val = n.val := by simpa using ‹¬(count != n) = true›
              rw [← hc, hn])
       · exact r_post r_post1 y (by rw [b2_post]; exact hy) r_post3 r_post4)
termination_by words.length - b.val
decreasing_by all_goals (simp_all; scalar_tac)

@[step] theorem mds_loop.spec (words : Slice (alloc.vec.Vec Shard)) (n k a : Std.Usize)
    (ha : a.val ≤ words.length) :
    formal.environment.model.code.mds_loop words n k a ⦃ r => r = true →
      ∀ x ∈ words.val.drop a.val, WF x.val n.val → ∀ y ∈ words.val, WF y.val n.val →
        k.val ≤ agr x.val y.val n.val → agr x.val y.val n.val = n.val ⦄ := by
  unfold formal.environment.model.code.mds_loop
  step*
  · have := (b_post.mp ‹b = true›).1
    simp only [basic.deref_val] at this
    simp [Slice.length, this]
  all_goals first
    | (intro _ x hx
       have : words.val.length ≤ a.val := by scalar_tac
       simp [List.drop_of_length_le this] at hx)
    | (have hd := List.drop_eq_getElem_cons (l := words.val) (i := a.val) (by scalar_tac)
       rw [hd, List.mem_cons] at r_post2
       rcases r_post2 with hx | hx
       · rw [hx, ← v_post] at r_post3 r_post6 ⊢
         first
           | (exact absurd (b_post.mpr (by simpa using r_post3)) ‹¬b = true›)
           | (have := b1_post ‹b1 = true› y (by simpa using r_post4) r_post5
                (by simpa using r_post6)
              simpa using this)
       · exact r_post r_post1 x (by rw [a1_post]; exact hx) r_post3 y r_post4 r_post5 r_post6)
termination_by words.length - a.val
decreasing_by all_goals (simp_all; scalar_tac)

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)

theorem mds_spec (words : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (n k : Std.Usize) :
    formal.environment.model.code.mds words n k ⦃ b => b = true → MDS (words.val.map (fun w => w.val)) n.val k.val ⦄ := by
  unfold formal.environment.model.code.mds
  step*
  have hb := b_post1
  have r_post := b_post
  intro a ha c hc hwa hwc ps hnd hk hps
  simp only [List.mem_map] at ha hc
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hc
  have hsub : ps ⊆ (List.range' 0 n.val).filter (fun j => x.val[j]? = y.val[j]?) := by
    intro p hp
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨⟨Nat.zero_le _, by have := (hps p hp).1; omega⟩, (hps p hp).2⟩
  have hle := (hnd.subperm hsub).length_le
  have key := r_post hb x (by simpa using hx) hwa y hy hwc (by unfold agr; omega)
  unfold agr at key
  have hall := List.length_filter_eq_length_iff.mp (by rw [key, List.length_range'])
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n.val
  · have := hall j (by simp [List.mem_range'_1]; omega)
    simpa using this
  · rw [List.getElem?_eq_none (by have := hwa.1; omega),
      List.getElem?_eq_none (by have := hwc.1; omega)]

theorem encode_loop.spec (k m : Std.Usize) (originals : Slice Shard) (w : Std.Usize)
    (hkm : k.val + m.val ≤ Usize.max) (hlen : originals.length = k.val)
    (hw : w.val ≤ model.words.length) :
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.encode_loop
      model k m originals w ⦃ r => match r with
      | .Ok rec => ∃ x ∈ table model, WF x (k.val + m.val) ∧ x.take k.val = originals.val ∧
          rec.val = x.drop k.val
      | .Err _ => ∀ x ∈ model.words.val.drop w.val, WF x.val (k.val + m.val) →
          x.val.take k.val ≠ originals.val ⦄ := by
  unfold formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.encode_loop
  step*
  · have h1 := (b_post.mp ‹b = true›).1
    simp only [basic.deref_val, i1_post] at h1
    simp only [Slice.length, basic.deref_val, h1] at hlen ⊢; omega
  · simp; scalar_tac
  · have hwf := b_post.mp ‹b = true›
    simp only [basic.deref_val, i1_post] at hwf
    have hst := b1_post.mp ‹b1 = true›
    simp only [basic.deref_val] at hst
    refine ⟨v.val, ?_, hwf, ?_, ?_⟩
    · simp only [table, List.mem_map]
      exact ⟨v, by rw [v_post]; exact List.getElem_mem _, rfl⟩
    · rw [take_eq_iff _ _ _ hlen]
      intro j hj; exact hst j (Nat.zero_le _) (by simp only [Slice.length] at hlen ⊢; omega)
    · simpa using v1_post
  · have hd := List.drop_eq_getElem_cons (l := model.words.val) (i := w.val) (by scalar_tac)
    cases r with
    | Ok rec => exact r_post
    | Err e =>
      simp only at r_post ⊢
      rw [hd]
      intro x hx hwfx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        have hst := ‹¬b1 = true›
        rw [b1_post] at hst
        simp only [basic.deref_val] at hst
        rw [← v_post, ne_eq, take_eq_iff _ _ _ hlen]
        intro H; apply hst; intro j _ hj
        exact H j (by simp only [Slice.length] at hlen hj; omega)
      · exact r_post x (by rw [w1_post]; exact hx) hwfx
  · have hd := List.drop_eq_getElem_cons (l := model.words.val) (i := w.val) (by scalar_tac)
    cases r with
    | Ok rec => exact r_post
    | Err e =>
      simp only at r_post ⊢
      rw [hd]
      intro x hx hwfx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        have hb := ‹¬b = true›
        rw [b_post] at hb
        simp only [basic.deref_val, i1_post] at hb
        rw [← v_post] at hwfx
        exact absurd hwfx hb
      · exact r_post x (by rw [w1_post]; exact hx) hwfx
  · intro x hx
    have : model.words.val.length ≤ w.val := by scalar_tac
    simp [List.drop_of_length_le this] at hx
termination_by model.words.length - w.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem encode_spec (k m : Std.Usize) (originals : Slice Shard)
    (hkm : k.val + m.val ≤ Usize.max) :
    (MB hi ci).encode model k m originals ⦃ r => match r with
      | .Ok rec => ∃ w ∈ table model, WF w (k.val + m.val) ∧ w.take k.val = originals.val ∧
          rec.val = w.drop k.val
      | .Err _ => originals.length ≠ k.val ∨
          ∀ w ∈ table model, WF w (k.val + m.val) → w.take k.val ≠ originals.val ⦄ := by
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.encode]
  split
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, Slice.len_val] at hne
    simp only [Std.WP.spec_ok]
    exact Or.inl hne
  · rename_i he
    simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff, Slice.len_val, Decidable.not_not,
      Bool.not_eq_true, bne_eq_false_iff_eq] at he
    apply Std.WP.spec_mono (encode_loop.spec model k m originals 0#usize hkm he (by simp))
    intro r h
    cases r with
    | Ok rec => exact h
    | Err e =>
      simp only at h ⊢
      refine Or.inr (fun x hx hwf => ?_)
      simp only [table, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact h v (by simpa using hv) hwf

theorem recover_loop.spec (k m : Std.Usize) (po pr : Slice (Std.Usize × Shard)) (w : Std.Usize)
    (hkm : k.val + m.val ≤ Usize.max)
    (hpo : ∀ q ∈ po.val, (0#usize).val + q.1.val ≤ Usize.max)
    (hpr : ∀ q ∈ pr.val, k.val + q.1.val ≤ Usize.max)
    (hw : w.val ≤ model.words.length) :
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.recover_loop
      model k m po pr w ⦃ r => match r with
      | .Ok word => word.val ∈ table model ∧ WF word.val (k.val + m.val) ∧
          Through word.val 0 po.val ∧ Through word.val k.val pr.val
      | .Err _ => ∀ x ∈ model.words.val.drop w.val, WF x.val (k.val + m.val) →
          ¬ (Through x.val 0 po.val ∧ Through x.val k.val pr.val) ⦄ := by
  unfold formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.recover_loop
  simp only [vec_vec_clone]
  step*
  · have hwf := b_post.mp ‹b = true›
    have h1 := b1_post.mp ‹b1 = true›
    have h2 := b2_post.mp ‹b2 = true›
    simp only [basic.deref_val, i1_post, List.drop_zero] at hwf h1 h2
    refine ⟨?_, hwf, by simpa using h1, h2⟩
    simp only [table, List.mem_map]
    exact ⟨v, by rw [v_post]; exact List.getElem_mem _, rfl⟩
  all_goals first
    | (intro x hx
       have : model.words.val.length ≤ w.val := by scalar_tac
       simp [List.drop_of_length_le this] at hx)
    | (have hd := List.drop_eq_getElem_cons (l := model.words.val) (i := w.val) (by scalar_tac)
       cases r with
       | Ok word => exact r_post
       | Err e =>
         simp only at r_post ⊢
         rw [hd]
         intro x hx hwfx
         simp only [List.mem_cons] at hx
         rcases hx with hx | hx
         · subst hx
           rw [← v_post] at hwfx ⊢
           first
             | (rintro ⟨_, h2⟩; apply ‹¬b2 = true›; rw [b2_post]; simpa using h2)
             | (rintro ⟨h1, _⟩; apply ‹¬b1 = true›; rw [b1_post]; simpa using h1)
             | (exact absurd (b_post.mpr (by simpa [i1_post] using hwfx)) ‹¬b = true›)
         · exact r_post x (by rw [w1_post]; exact hx) hwfx)
termination_by model.words.length - w.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem recover_spec (k m : Std.Usize) (po pr : Slice (Std.Usize × Shard))
    (hkm : k.val + m.val ≤ Usize.max) (hpo : ∀ q ∈ po.val, q.1.val < k.val)
    (hpr : ∀ q ∈ pr.val, q.1.val < m.val) :
    (MB hi ci).recover model k m po pr ⦃ r => match r with
      | .Ok word => word.val ∈ table model ∧ WF word.val (k.val + m.val) ∧
          Through word.val 0 po.val ∧ Through word.val k.val pr.val
      | .Err _ => ∀ w ∈ table model, WF w (k.val + m.val) →
          ¬ (Through w 0 po.val ∧ Through w k.val pr.val) ⦄ := by
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.recover]
  apply Std.WP.spec_mono (recover_loop.spec model k m po pr 0#usize hkm
    (fun q hq => by have := hpo q hq; simp; omega)
    (fun q hq => by have := hpr q hq; omega) (by simp))
  intro r h
  cases r with
  | Ok word => exact h
  | Err e =>
    simp only at h ⊢
    intro x hx hwf
    simp only [table, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact h v (by simpa using hv) hwf

theorem hash_many_spec (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (shards : Slice Shard) :
    (MB hi ci).hash_many model shards ⦃ ds =>
      ds.val = shards.val.map (fun x => f (alloc.vec.Vec.deref x)) ⦄ := by
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.hash_many]
  apply Std.WP.spec_mono (hash_many_loop.spec hi model f hf shards _ 0#usize (by simp) (by simp))
  intro ds h
  simpa using h

theorem check_eq (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (total : Std.U16) (commitment : Digest) (index : Std.U16) (shard : Shard) (sidx : Std.U16)
    (proof : P) :
    rules.check (MB hi ci) model total commitment index shard sidx proof =
      ok (checkP f lv vf total commitment index shard sidx proof) := by
  simp only [rules.check, rules.check_metadata, rules.check_digest, checkP, MB,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.hash,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.bytes,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.leaves,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.verify,
    hf, hlv, hvf, vec_clone']
  have hl : (alloc.vec.Vec.deref shard).len = alloc.vec.Vec.len shard := by
    simp [alloc.vec.Vec.deref, Slice.len, alloc.vec.Vec.len]
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.rem_spec (alloc.vec.Vec.deref shard).len
    (y := 2#usize) (by simp))
  have hc1 : (UScalar.cast UScalarTy.U32 total).val = total.val := by
    simp [UScalar.cast_val_eq]; scalar_tac
  simp only [lift, bind_tc_ok, Std.bind_ok, hz]
  rw [hl]
  by_cases h1 : total.val ≤ index.val
  · have h1' : index ≥ total := h1
    simp [h1, h1']
  · have h1' : ¬ index ≥ total := h1
    simp only [h1, h1', ite_false]
    have hlen : alloc.vec.Vec.length shard = (alloc.vec.Vec.deref shard).len.val := by simp [hl]
    have e0 : ((alloc.vec.Vec.deref shard).len = 0#usize) ↔ alloc.vec.Vec.length shard = 0 := by
      rw [hlen]; constructor
      · intro h; simp [h]
      · intro h; scalar_tac
    have hz2 : z.val = alloc.vec.Vec.length shard % 2 := by rw [hzv, hlen]; rfl
    have e1 : (z != 0#usize) = true ↔ alloc.vec.Vec.length shard % 2 = 1 := by
      have : z.val < 2 := by rw [hz2]; omega
      rw [← hz2]; simp only [bne_iff_ne, ne_eq, UScalar.val_eq_imp_iff]
      have h0 : (0#usize).val = 0 := rfl
      rw [h0]; omega
    have e2 : (lv proof != UScalar.cast UScalarTy.U32 total) = true ↔ (lv proof).val ≠ total.val := by
      simp only [bne_iff_ne, ne_eq]; rw [← hc1]; constructor
      · intro h h'; exact h (UScalar.val_eq_imp_iff.mpr h')
      · intro h h'; exact h (by rw [h'])
    have e3 : (sidx != index) = true ↔ sidx ≠ index := by simp
    rw [hl] at e0
    by_cases c0 : alloc.vec.Vec.length shard = 0
    · have := e0.mpr c0
      simp only [this, c0, true_or, ite_true, bind_tc_ok, Std.bind_ok]
    · have c0' := mt e0.mp c0
      simp only [c0', c0, false_or, ite_false]
      by_cases c1 : alloc.vec.Vec.length shard % 2 = 1
      · have := e1.mpr c1
        simp only [this, c1, ite_true, bind_tc_ok, Std.bind_ok]
      · have c1' := mt e1.mp c1
        simp only [Bool.not_eq_true] at c1'
        simp only [c1', c1, ite_false, Bool.false_eq_true, bind_tc_ok, Std.bind_ok]
        by_cases c2 : (lv proof).val ≠ total.val
        · have := e2.mpr c2
          simp only [this, ite_true, bind_tc_ok, Std.bind_ok]
          simp only [ne_eq] at c2 ⊢
          simp only [c2, not_false_eq_true, ite_true]
        · have c2' := mt e2.mp c2
          simp only [Bool.not_eq_true] at c2'
          simp only [c2', c2, ite_false, Bool.false_eq_true, bind_tc_ok, not_false_eq_true]
          by_cases c3 : sidx = index
          · simp only [c3, bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq,
              not_true_eq_false, Std.bind_ok, bind_tc_ok]
            split <;> rfl
          · have := e3.mpr c3
            simp only [this, ite_true, ne_eq, c3, not_false_eq_true, Std.bind_ok, bind_tc_ok]

/-- The value of an `Ok`, if any. -/
def okOf {α β : Type _} : core.result.Result α β → Option α
  | .Ok x => some x
  | .Err _ => none

theorem check_all_loop.spec (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (total : Std.U16) (root : Digest) (chunks : Slice (rules.Chunk Shard P))
    (checked : alloc.vec.Vec (rules.Checked Digest Shard)) (i : Std.Usize)
    (hi' : i.val ≤ chunks.length) (room : checked.length + (chunks.length - i.val) ≤ Usize.max) :
    formal.environment.harness.check_all_loop hi ci model total root chunks checked i ⦃ r => match r with
      | some cs => cs.val.map some = checked.val.map some ++ (chunks.val.drop i.val).map
          (fun c => okOf (checkP f lv vf total root c.index c.shard c.index c.proof))
      | none => ∃ j, ∃ (h : j < chunks.length), ∃ e,
          checkP f lv vf total root chunks.val[j].index chunks.val[j].shard chunks.val[j].index
            chunks.val[j].proof = .Err e ⦄ := by
  unfold formal.environment.harness.check_all_loop
  simp only [check_eq hi ci model f hf lv hlv vf hvf]
  step*
  · simp_all [alloc.vec.Vec.length]; scalar_tac
  · have hd := List.drop_eq_getElem_cons (l := chunks.val) (i := i.val) (by scalar_tac)
    cases r with
    | some cs =>
      simp only at r_post ⊢
      have hc : okOf (checkP f lv vf total root chunk.index chunk.shard chunk.index chunk.proof)
          = some c := by
        rw [show checkP f lv vf total root chunk.index chunk.shard chunk.index chunk.proof = .Ok c
          by assumption]
        rfl
      rw [r_post, checked1_post, i2_post, hd, List.map_cons]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, ← chunk_post, hc]
    | none => exact r_post
  · have : chunks.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by chunks.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem check_all_spec (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (total : Std.U16) (root : Digest) (chunks : Slice (rules.Chunk Shard P)) :
    formal.environment.harness.check_all hi ci model total root chunks ⦃ r => match r with
      | some cs => cs.length = chunks.length ∧ ∀ i (h1 : i < chunks.length) (h2 : i < cs.length),
          checkP f lv vf total root chunks.val[i].index chunks.val[i].shard chunks.val[i].index
            chunks.val[i].proof = .Ok cs.val[i]
      | none => ∃ i, ∃ (h : i < chunks.length), ∃ e,
          checkP f lv vf total root chunks.val[i].index chunks.val[i].shard chunks.val[i].index
            chunks.val[i].proof = .Err e ⦄ := by
  unfold formal.environment.harness.check_all
  apply Std.WP.spec_mono (check_all_loop.spec hi ci model f hf lv hlv vf hvf total root chunks _ 0#usize
    (by simp) (by simp))
  intro r h
  cases r with
  | none => exact h
  | some cs =>
    simp at h
    have hlen := congrArg List.length h
    simp only [List.length_map] at hlen
    refine ⟨by simp [alloc.vec.Vec.length, Slice.length, hlen], ?_⟩
    intro j h1 h2
    have hj := congrArg (fun l => l[j]?) h
    simp only [List.getElem?_map] at hj
    have h2' : j < cs.val.length := by simpa [alloc.vec.Vec.length] using h2
    rw [List.getElem?_eq_getElem h2', List.getElem?_eq_getElem h1] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    generalize checkP f lv vf total root chunks.val[j].index chunks.val[j].shard chunks.val[j].index
      chunks.val[j].proof = x at hj ⊢
    cases x <;> simp_all [okOf]

end

theorem permutation_spec (order : Slice Std.Usize) (len : Std.Usize) :
    formal.environment.harness.permutation order len ⦃ b => b = true →
      order.length = len.val ∧ (order.val.map (fun i => i.val)).Nodup ∧
        ∀ x ∈ order.val, x.val < len.val ⦄ := by
  unfold formal.environment.harness.permutation
  step*
  have hl : order.val.length = len.val := by simpa using ‹¬(order.len != len) = true›
  obtain ⟨h1, h2⟩ := b_post b_post1
  simp only [List.drop_zero] at h1 h2
  exact ⟨hl, (List.nodup_map_iff (fun a b h => UScalar.val_eq_imp_iff.mpr h)).mpr h2, h1⟩

theorem reorder_spec (chunks : Slice (rules.Checked Digest Shard)) (order : Slice Std.Usize)
    (h : ∀ x ∈ order.val, x.val < chunks.length) :
    formal.environment.harness.reorder chunks order ⦃ r =>
      r.length = order.length ∧ ∀ j (h1 : j < r.length) (h2 : j < order.length),
        ∃ (h3 : order.val[j].val < chunks.length), r.val[j] = chunks.val[order.val[j].val] ⦄ := by
  unfold formal.environment.harness.reorder
  apply Std.WP.spec_mono (reorder_loop.spec chunks order _ 0#usize (by simp) h (by simp))
  intro r hr
  simp at hr
  have hlen := congrArg List.length hr
  simp only [List.length_map] at hlen
  refine ⟨by simp [alloc.vec.Vec.length, Slice.length, hlen], ?_⟩
  intro j h1 h2
  have hb : order.val[j].val < chunks.length := h _ (List.getElem_mem _)
  refine ⟨hb, ?_⟩
  have hj := congrArg (fun l => l[j]?) hr
  simp only [List.getElem?_map] at hj
  have h1' : j < r.val.length := by simpa [alloc.vec.Vec.length] using h1
  rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2] at hj
  simp only [Option.map_some, Option.some.injEq] at hj
  have hb' : order.val[j].val < chunks.val.length := hb
  rw [List.getElem?_eq_getElem hb'] at hj
  simpa using hj

theorem count_index_spec (chunks : Slice (rules.Checked Digest Shard)) (index : Std.U16) :
    formal.environment.harness.count_index chunks index ⦃ c =>
      c.val = (chunks.val.filter (fun x => x.index = index)).length ⦄ := by
  unfold formal.environment.harness.count_index
  step*
  simpa using c_post

theorem shards_of_spec {P : Type _} (chunks : Slice (rules.Chunk Shard P)) :
    formal.environment.harness.shards_of chunks ⦃ s => s.val = chunks.val.map (fun c => c.shard) ⦄ := by
  unfold formal.environment.harness.shards_of
  step*
  simpa using s_post

theorem digests_of_spec {H C : Type _} (hi : formal_hash.Hash H Shard Digest) (model : formal.environment.model.Model H C)
    (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (shards : Slice Shard) :
    formal.environment.harness.digests_of hi model shards ⦃ ds =>
      ds.val = shards.val.map (fun x => f (alloc.vec.Vec.deref x)) ⦄ := by
  unfold formal.environment.harness.digests_of
  apply Std.WP.spec_mono (digests_of_loop.spec hi model f hf shards _ 0#usize (by simp) (by simp))
  intro ds h
  simpa using h

end commonware_verification_coding.formal.modelspec
