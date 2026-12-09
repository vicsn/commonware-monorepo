module

public import CommonwareCoding.ModelSpec

/-! # Checking binds a shard to its commitment

`formal.claims.check_binds` returns `true`: two shards that pass `check` at one index against one
root are equal, unless the commitment opens that index to two different digests, or the two
shards collide. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.checkbinds

open commonware_verification_coding.formal.modelspec

theorem slice_ne_ok (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
      ok (decide (a ≠ b)) := by
  have h := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
    (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b (fun x y => by
      by_cases hxy : x = y <;> simp [core.cmp.PartialEqU8, liftFun2, hxy]))
  obtain ⟨v, hv, hp⟩ := ok_of_spec h
  change core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = _
  rw [hv]
  cases v <;> simp_all

theorem vec_shared_ne_ok (a b : Shard) :
    core.cmp.impls.PartialEqShared.ne (core.cmp.PartialEqVec core.cmp.PartialEqU8) a b =
      ok (decide (a ≠ b)) := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEqVec]
  exact vec_ne_ok a b

theorem array_ne_ok (a b : Digest) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, basic.array_eq_ok]

theorem checkP_ok {P : Type _} (f : Slice Std.U8 → Digest) (lv : P → Std.U32)
    (vf : P → Std.U32 → Digest → Digest → Bool) (total : Std.U16) (commitment : Digest)
    (index : Std.U16) (shard : Shard) (sidx : Std.U16) (proof : P) (x : rules.Checked Digest Shard)
    (h : checkP f lv vf total commitment index shard sidx proof = .Ok x) :
    x = { root := commitment, shard := shard, index := index, digest := f (alloc.vec.Vec.deref shard) } ∧
      vf proof (UScalar.cast .U32 index) (f (alloc.vec.Vec.deref shard)) commitment = true := by
  unfold checkP at h
  split_ifs at h with h1 h2 h3 h4 h5
  simp only [core.result.Result.Ok.injEq] at h
  exact ⟨h.symm, h5⟩

theorem check_binds_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.CheckBinds P)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v)
    (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.check_binds hi ci model input = ok true := by
  rcases input with ⟨total, root, index, a, b⟩
  obtain ⟨f, hf⟩ := basic.hash_total hi model.hasher (hh _)
  let lv : P → Std.U32 := fun p => Classical.choose (hl model.commitment p)
  have hlv : ∀ p, ci.leaves model.commitment p = ok (lv p) :=
    fun p => Classical.choose_spec (hl model.commitment p)
  let vf : P → Std.U32 → Digest → Digest → Bool := fun p i d r =>
    Classical.choose (hv model.commitment p i d r)
  have hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r) :=
    fun p i d r => Classical.choose_spec (hv model.commitment p i d r)
  clear_value lv vf
  unfold formal.claims.check_binds
  dsimp only
  rw [check_eq hi ci model f hf lv hlv vf hvf, check_eq hi ci model f hf lv hlv vf hvf]
  simp only [bind_tc_ok, Std.bind_ok]
  cases hx : checkP f lv vf total root index a.shard a.index a.proof with
  | Err e => simp
  | Ok x =>
    cases hy : checkP f lv vf total root index b.shard b.index b.proof with
    | Err e => simp
    | Ok y =>
      obtain ⟨rfl, hxv⟩ := checkP_ok _ _ _ _ _ _ _ _ _ x hx
      obtain ⟨rfl, hyv⟩ := checkP_ok _ _ _ _ _ _ _ _ _ y hy
      simp only [vec_eq_ok, basic.array_eq_ok, array_ne_ok, hvf, hxv, hyv,
        formal.claims.terms.hash_collision, vec_shared_ne_ok, basic.collides_ok hi model.hasher f hf,
        lift, bind_tc_ok, Std.bind_ok]
      by_cases hs : a.shard = b.shard
      · simp [hs]
      · by_cases hd : f (alloc.vec.Vec.deref a.shard) = f (alloc.vec.Vec.deref b.shard)
        · simp [hs, hd]
        · simp [hs, hd]

end commonware_verification_coding.formal.checkbinds
