module

public import CommonwareCoding.Gen.Funs

/-! # Shared names and lemmas

Short names for the model's instances, what its trivial methods return, and what `bytes_eq` and
`collides` of the shared hash model return. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal

/-- A digest of the model. -/
abbrev Digest := Aeneas.Std.Array Std.U8 32#usize

/-- A shard of the model. -/
abbrev Shard := alloc.vec.Vec Std.U8

/-- The model's instance of production's `Backend`. -/
abbrev MB {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P) :=
  formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple
    hi ci

/-- The model's payload instance, a byte slice. -/
abbrev SP := Shared0SliceU8.Insts.Commonware_verification_codingRulesPayload

namespace basic

theorem slice_clone_u8 (s : Slice Std.U8) : Slice.clone core.clone.CloneU8.clone s = ok s := by
  have h := Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s)
    (by intro x _; simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, liftFun1])
  cases hc : Slice.clone core.clone.CloneU8.clone s <;> simp_all

theorem vec_clone (v : alloc.vec.Vec Std.U8) :
    (core.clone.CloneallocvecVec core.clone.CloneU8).clone v = ok v := by
  have h := slice_clone_u8 v.slice
  simp only [core.clone.CloneallocvecVec, alloc.vec.CloneVec.clone]
  simp only [core.clone.CloneU8] at h
  rw [h]
  simp

@[simp] theorem deref_val {α : Type _} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem allM_zip_eq {α : Type _} [DecidableEq α] (p : α × α → Result Bool)
    (hp : ∀ x y, p (x, y) = ok (decide (x = y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM p (List.zip l1 l2) = ok (decide (l1 = l2))
  | [], [], _ => by simp [List.allM_nil, pure]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.allM_cons, hp]
    by_cases hxy : x = y
    · subst hxy
      have := allM_zip_eq p hp xs ys h
      simp only [decide_true, ite_true, this]
      simp
    · simp only [hxy, decide_false]
      simp [pure]
      intro e; exact absurd e hxy

theorem array_eq_ok (a b : Digest) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hl : a.length = b.length := by simp
  simp only [hl, ite_true]
  refine (allM_zip_eq _ ?_ a.val b.val (by simp)).trans ?_
  · intro x y
    by_cases hxy : x = y <;> simp [core.cmp.PartialEqU8, liftFun2, hxy]
  · simp [Array.eq_iff]

theorem same_ok {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C) (a b : Digest) :
    (MB hi ci).same model a b = ok (decide (a = b)) := by
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.same,
    array_eq_ok]

@[step] theorem same_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C) (a b : Digest) :
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.same
      hi ci model a b ⦃ r => r = decide (a = b) ⦄ := by
  have := same_ok hi ci model a b
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple] at this
  rw [this]; simp

@[step] theorem bytes_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C) (s : Shard) :
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.bytes
      hi ci model s ⦃ r => r = alloc.vec.Vec.deref s ⦄ := by
  simp [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.bytes]

@[step] theorem vec_clone_spec (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by
  have := vec_clone v
  simp only [core.clone.CloneallocvecVec] at this
  rw [this]; simp

@[simp] theorem deref_length {α : Type _} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).length = v.length := by
  simp [Slice.length, alloc.vec.Vec.length]

theorem slice_eq_ok (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  by_cases hl : a.length = b.length
  · simp only [hl, ite_true]
    refine (allM_zip_eq _ ?_ a.val b.val hl).trans ?_
    · intro x y
      by_cases hxy : x = y <;> simp [core.cmp.PartialEqU8, liftFun2, hxy]
    · simp [Slice.eq_iff]
  · simp only [hl, ite_false]
    have : a ≠ b := fun h => hl (by rw [h])
    simp [this]

@[step] theorem shared_ne_slice_spec (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
      ⦃ r => r = decide (a ≠ b) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne, Slice.Insts.CoreCmpPartialEqSlice,
    core.cmp.PartialEq.ne.trait_default]
  have := core.cmp.PartialEq.ne.default.spec (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) a b
    (by rw [slice_eq_ok]; simp)
  apply WP.spec_mono this
  intro r hr
  by_cases h : a = b <;> simp_all

/-- A hash that returns on every shard is a function of the shard's bytes. -/
theorem hash_total {H : Type _} (hi : formal_hash.Hash H Shard Digest) (x : H)
    (h : ∀ s, ∃ v, hi.hash x s = ok v) :
    ∃ f : Slice Std.U8 → Digest, ∀ s, hi.hash x s = ok (f (alloc.vec.Vec.deref s)) := by
  refine ⟨fun s => Classical.choose (h (alloc.vec.Vec.from s.val s.property)), fun s => ?_⟩
  have e : alloc.vec.Vec.from (alloc.vec.Vec.deref s).val (alloc.vec.Vec.deref s).property = s := by
    simp
  simp only [e]
  exact Classical.choose_spec (h s)

/-- `bytes_eq_loop` from index `i` decides equality, given equal lengths and equal prefixes. -/
theorem bytes_eq_loop_spec (a b : Slice Std.U8) (i : Std.Usize) (len : a.length = b.length)
    (le : i.val ≤ a.length) (prefix_eq : a.val.take i.val = b.val.take i.val) :
    formal_hash.bytes_eq_loop a b i ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold formal_hash.bytes_eq_loop
  step*
  · have same : i2 = i3 := UScalar.eq_of_val_eq (by simpa using ‹¬(i2 != i3) = true›)
    have lt : i.val < a.val.length := by scalar_tac
    have ltb : i.val < b.val.length := by scalar_tac
    rw [i4_post, List.take_add_one, List.take_add_one, prefix_eq]
    simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem ltb, ← i2_post, ← i3_post,
      same]
  · have done : a.length ≤ i.val := by scalar_tac
    have done' : b.val.length ≤ i.val := by scalar_tac
    rw [List.take_of_length_le done, List.take_of_length_le done'] at prefix_eq
    simp only [true_iff]
    exact Slice.ext a b prefix_eq
termination_by a.length - i.val
decreasing_by scalar_decr_tac

theorem spec_exists {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

/-- `bytes_eq` decides equality. -/
theorem bytes_eq_ok (a b : Slice Std.U8) : formal_hash.bytes_eq a b = ok (decide (a = b)) := by
  have h : formal_hash.bytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
    unfold formal_hash.bytes_eq
    simp only []
    split
    · rename_i differ
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro rfl
      simp at differ
    · rename_i same
      exact bytes_eq_loop_spec a b 0#usize
        (by have := UScalar.eq_of_val_eq (by simpa using same : a.len.val = b.len.val)
            simpa using congrArg UScalar.val this) (by simp) (by simp)
  obtain ⟨r, hr, hp⟩ := spec_exists h
  rw [hr]; cases r <;> simp_all

/-- `collides` compares the digests of two shards under the model's hash. -/
theorem collides_ok {H : Type _} (hi : formal_hash.Hash H Shard Digest) (x : H)
    (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash x s = ok (f (alloc.vec.Vec.deref s)))
    (a b : Shard) :
    formal_hash.collides hi (Array.Insts.CoreConvertAsRefSlice Std.U8 32#usize) x a b =
      ok (decide (f (alloc.vec.Vec.deref a) = f (alloc.vec.Vec.deref b))) := by
  unfold formal_hash.collides formal_hash.same
  simp only [hf, bind_tc_ok, Std.bind_ok, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, bytes_eq_ok]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h; simpa [Slice.eq_iff, Array.eq_iff] using h
  · intro h; rw [h]

end basic
end commonware_verification_coding.formal
