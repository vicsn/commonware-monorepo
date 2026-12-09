module

public import CommonwareCoding.Agree

/-! # Completeness

Proves `encoded_shards_check` of `coding/src/reed_solomon/formal/claims.rs`. Checked; nothing here
is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.completeness
open collect steps modelspec layout decodespec decodemain encodespec unique agree

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
  (vf : P → Std.U32 → Digest → Digest → Bool)
  (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))

include hf hlv hvf in
theorem opens_eq (total : Std.U16) (root : Digest) (chunk : rules.Chunk Shard P) :
    formal.claims.terms.opens hi ci model total root chunk =
      ok (decide (lv chunk.proof = UScalar.cast .U32 total ∧
        vf chunk.proof (UScalar.cast .U32 chunk.index) (f (alloc.vec.Vec.deref chunk.shard)) root
          = true)) := by
  unfold formal.claims.terms.opens
  simp only [hlv, hf, hvf, lift]
  by_cases h : lv chunk.proof = UScalar.cast .U32 total <;> simp [h]

include hf hlv hvf in
theorem checks_at_true (total : Std.U16) (root : Digest) (i : Std.Usize)
    (chunk : rules.Chunk Shard P) (sl : Nat) (hsl0 : 0 < sl) (hsl2 : sl % 2 = 0)
    (hci : chunk.index.val = i.val) (hcs : chunk.shard.length = sl) (hit : i.val < total.val) :
    formal.claims.terms.checks_at hi ci model total root i chunk ⦃ r => r = true ⦄ := by
  unfold formal.claims.terms.checks_at
  step*
  rw [opens_eq hi ci model f hf lv hlv vf hvf]
  by_cases ho : lv chunk.proof = UScalar.cast .U32 total ∧
      vf chunk.proof (UScalar.cast .U32 chunk.index) (f (alloc.vec.Vec.deref chunk.shard)) root = true
  · simp only [ho, and_self, decide_true]
    step*
    have hi3 : i2.val = i.val := by rw [i2_post]; scalar_tac
    have hidx : chunk.index = i2 := by apply UScalar.eq_of_val_eq; rw [hi3, hci]
    have hcp : checkP f lv vf total root i2 chunk.shard chunk.index chunk.proof =
        .Ok (rules.Checked.mk root chunk.shard i2 (f (alloc.vec.Vec.deref chunk.shard))) := by
      unfold checkP
      have c1 : ¬ total.val ≤ i2.val := by rw [hi3]; omega
      have c2 : ¬ (chunk.shard.length = 0 ∨ chunk.shard.length % 2 = 1) := by rw [hcs]; omega
      have c3 : ¬ (lv chunk.proof).val ≠ total.val := by
        rw [ho.1]; simp only [ne_eq, not_not]; scalar_tac
      have c4 : ¬ chunk.index ≠ i2 := by simp [hidx]
      have c5 : vf chunk.proof (UScalar.cast .U32 i2) (f (alloc.vec.Vec.deref chunk.shard)) root
          = true := by rw [← hidx]; exact ho.2
      simp only [c1, c2, c3, c4, c5, ite_false, ite_true]
    rw [check_eq hi ci model f hf lv hlv vf hvf, hcp]
    simp only [vec_eq_ok, hf, basic.array_eq_ok]
    step*
  · simp only [ho, decide_false]
    step*

include hf hlv hvf in
theorem each_checks_loop_true (total : Std.U16) (root : Digest)
    (chunks : Slice (rules.Chunk Shard P)) (sl : Nat) (hsl0 : 0 < sl) (hsl2 : sl % 2 = 0)
    (hcl : chunks.length = total.val)
    (hcj : ∀ j (hj : j < chunks.length), (chunks.val[j]).index.val = j ∧
      (chunks.val[j]).shard.length = sl)
    (i : Std.Usize) :
    formal.claims.terms.each_checks_loop hi ci model total root chunks i ⦃ r => r = true ⦄ := by
  unfold formal.claims.terms.each_checks_loop
  step*
  have hil : i.val < chunks.val.length := by scalar_tac
  obtain ⟨hci, hcs⟩ := hcj i.val hil
  apply WP.spec_bind (checks_at_true hi ci model f hf lv hlv vf hvf total root i c sl hsl0 hsl2
    (by rw [c_post]; exact hci) (by rw [c_post]; exact hcs) (by simp only [Slice.length] at hcl; omega))
  rintro _ rfl
  step*
termination_by chunks.length - i.val
decreasing_by all_goals scalar_tac

end

theorem encoded_shards_check_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.EncodedShardsCheck)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.encoded_shards_check hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, data⟩
  obtain ⟨f, hf⟩ := basic.hash_total hi model.hasher (hh _)
  obtain ⟨bd, hbd⟩ := pure_of_total (ci.build model.commitment) (hb _)
  obtain ⟨rt, hrt⟩ := pure_of_total (ci.root model.commitment) (hr _)
  obtain ⟨pv, hpv⟩ : ∃ pv : T → Std.U32 → Option P, ∀ t i, ci.prove model.commitment t i = ok (pv t i) :=
    ⟨fun t i => Classical.choose (hp _ t i), fun t i => Classical.choose_spec (hp _ t i)⟩
  obtain ⟨lv, hlv⟩ := pure_of_total (ci.leaves model.commitment) (hl _)
  obtain ⟨vf, hvf⟩ : ∃ vf : P → Std.U32 → Digest → Digest → Bool,
      ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r) :=
    ⟨fun p i d r => Classical.choose (hv _ p i d r), fun p i d r => Classical.choose_spec (hv _ p i d r)⟩
  apply eq_true_of_spec
  unfold formal.claims.encoded_shards_check
  dsimp only
  generalize alloc.vec.Vec.deref data = data
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  step*
  apply WP.spec_bind (encode_main hi ci model f hf bd hbd rt hrt pv hpv total min hval.1 hval.2 data)
  rintro r ⟨hok, -⟩
  cases r with
  | Err e => simp
  | Ok p =>
    obtain ⟨root, chunks⟩ := p
    obtain ⟨w, hw, hwf, henc, hsl, hfit, hcl, hcj, -⟩ := hok root chunks rfl
    have hcs := canon_spec data.length min.val hval.1
    have hwid : ∀ x ∈ w, x.length = canon data.length min.val := by
      intro x hx
      have h0 : 0 < w.length := by rw [hwf.1]; omega
      have := henc.1 (w[0]'h0) (by rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩)
      rw [← this]; exact hwf.2 x hx _ (List.getElem_mem _)
    simp only []
    have hlen : chunks.len = UScalar.cast .Usize total := by
      apply UScalar.eq_of_val_eq; simp only [alloc.vec.Vec.len_val]
      show chunks.val.length = _; rw [hcl]; scalar_tac
    step*
    unfold formal.claims.terms.each_checks
    apply each_checks_loop_true hi ci model f hf lv hlv vf hvf total root (alloc.vec.Vec.deref chunks)
      (canon data.length min.val) hcs.2.2.1 hcs.2.1 (by simpa using hcl)
    intro j hj
    obtain ⟨h1, h2⟩ := hcj j (by simpa using hj)
    simp only [basic.deref_val]
    refine ⟨h1, hwid _ (List.mem_of_getElem? h2)⟩

end commonware_verification_coding.formal.completeness
