module

public import CommonwareCoding.Gen.Funs
public import CommonwareVerification.Slice

/-! # Shared names and lemmas

Short names for the model's instances, what its trivial methods return, and what `collides` of the
shared hash model returns. Checked; nothing here is trusted. -/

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

@[step] theorem shared_ne_slice_spec (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
      ⦃ r => r = decide (a ≠ b) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne, Slice.Insts.CoreCmpPartialEqSlice,
    core.cmp.PartialEq.ne.trait_default]
  have := core.cmp.PartialEq.ne.default.spec (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) a b
    (by rw [CommonwareVerification.slice_eq_u8_ok]; simp)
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

/-- `collides` compares the digests of two shards under the model's hash. -/
theorem collides_ok {H : Type _} (hi : formal_hash.Hash H Shard Digest) (x : H)
    (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash x s = ok (f (alloc.vec.Vec.deref s)))
    (a b : Shard) :
    formal_hash.collides hi (Array.Insts.CoreConvertAsRefSlice Std.U8 32#usize) x a b =
      ok (decide (f (alloc.vec.Vec.deref a) = f (alloc.vec.Vec.deref b))) := by
  unfold formal_hash.collides formal_hash.same
  simp only [hf, bind_tc_ok, Std.bind_ok, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, CommonwareVerification.slice_eq_u8_ok]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h; simpa [Slice.eq_iff, Array.eq_iff] using h
  · intro h; rw [h]

end basic
end commonware_verification_coding.formal
