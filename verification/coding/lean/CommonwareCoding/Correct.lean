module

public import CommonwareCoding.Agree
public import CommonwareCoding.Complete

/-! # Correctness

Proves `encoded_shards_decode` of `coding/src/reed_solomon/formal/claims.rs`. Checked; nothing here
is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.correct
open collect steps modelspec layout decodespec decodemain encodespec unique agree complete

/-- A checked shard of the codeword `w` under `root`. -/
def OnWord (f : Slice Std.U8 → Digest) (root : Digest) (total : Nat) (w : List Shard) (c : CS) : Prop :=
  c.root = root ∧ c.index.val < total ∧ w[c.index.val]? = some c.shard ∧ c.digest = hs f c.shard

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

include hf in
theorem check_at_loop_spec (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (total : Std.U16) (root : Digest) (chunks : Slice (rules.Chunk Shard P)) (indices : Slice Std.U16)
    (w : List Shard) (hcl : chunks.length = total.val)
    (hcj : ∀ j (hj : j < chunks.length), w[j]? = some (chunks.val[j]).shard)
    (checked : alloc.vec.Vec CS) (i : Std.Usize) (hil : i.val ≤ indices.length)
    (hck : ∀ c ∈ checked.val, OnWord f root total.val w c)
    (hidx : checked.val.map (fun c => c.index) = indices.val.take i.val) :
    formal.environment.harness.check_at_loop hi ci model total root chunks indices checked i ⦃ r =>
      ∀ cs, r = some cs → (∀ c ∈ cs.val, OnWord f root total.val w c) ∧
        cs.val.map (fun c => c.index) = indices.val ⦄ := by
  unfold formal.environment.harness.check_at_loop
  step*
  · have hil' : i.val < indices.val.length := by scalar_tac
    have hiv : index.val = i2.val := by rw [index_post]; scalar_tac
    have hidl : index.val < chunks.val.length := by
      have : ¬ index ≥ chunks.len := by assumption
      scalar_tac
    rw [check_eq hi ci model f hf lv hlv vf hvf]
    cases hc : checkP f lv vf total root i2 chunk.shard chunk.index chunk.proof with
    | Err e => step*
    | Ok c =>
      obtain ⟨hcd, hcr, hcs, hci⟩ := checkP_digest f lv vf _ _ _ _ _ _ _ hc
      have hcl' : checked.val.length = i.val := by
        have := congrArg List.length hidx; simp at this; omega
      step*
      · intro c' hc'
        rw [checked1_post] at hc'
        rcases List.mem_append.1 hc' with h | h
        · exact hck c' h
        · simp at h; subst h
          refine ⟨hcr, ?_, ?_, hcd⟩
          · rw [hci, ← hiv]; simp only [Slice.length] at hcl; omega
          · rw [hci, ← hiv, hcs, chunk_post]
            exact hcj index.val hidl
      · rw [checked1_post, i4_post, List.map_append, hidx, List.take_add_one,
          List.getElem?_eq_getElem hil']
        simp [hci, i2_post]
  · intro cs hcs
    injection hcs with hcs
    subst hcs
    have hie : i.val = indices.val.length := by scalar_tac
    exact ⟨hck, by rw [hidx, hie, List.take_length]⟩
termination_by indices.length - i.val
decreasing_by all_goals scalar_tac

end

attribute [local step] mds_spec

theorem encoded_shards_decode_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.EncodedShardsDecode)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.encoded_shards_decode hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, data, indices⟩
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
  unfold formal.claims.encoded_shards_decode
  dsimp only
  generalize alloc.vec.Vec.deref data = data
  generalize alloc.vec.Vec.deref indices = indices
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  step*
  have hmds : MDS (table model) total.val min.val := by
    have := b1_post (by assumption)
    have e1 : i.val = total.val := by rw [i_post]; scalar_tac
    have e2 : i1.val = min.val := by rw [i1_post]; scalar_tac
    rw [e1, e2] at this; simpa [table] using this
  have hcnt : min.val ≤ indices.length := by
    have : ¬ indices.len < i3 := by assumption
    have e3 : i3.val = min.val := by rw [i3_post]; scalar_tac
    scalar_tac
  have hnd : (indices.val.map (fun i => i.val)).Nodup := by
    have := b2_post.1 (by assumption)
    simp only [List.drop_zero] at this
    exact this.map (fun a b h => UScalar.eq_of_val_eq h)
  apply WP.spec_bind (encode_main hi ci model f hf bd hbd rt hrt pv hpv total min hval.1 hval.2 data)
  rintro r ⟨hok, -⟩
  cases r with
  | Err e => simp
  | Ok p =>
    obtain ⟨root, chunks⟩ := p
    obtain ⟨w, hw, hwf, henc, hsl, hfit, hcl, hcj, hroot⟩ := hok root chunks rfl
    simp only []
    apply WP.spec_bind (check_at_loop_spec hi ci model f hf lv hlv vf hvf total root
      (alloc.vec.Vec.deref chunks) indices w (by simpa using hcl)
      (fun j hj => (hcj j (by simpa using hj)).2 |>.trans (by simp)) (alloc.vec.Vec.new _) 0#usize
      (by simp) (by simp) (by simp))
    intro o ho
    cases o with
    | none => simp
    | some cs =>
      obtain ⟨hck, hidx'⟩ := ho cs rfl
      simp only []
      have hwid : ∀ x ∈ w, x.length = canon data.length min.val := by
        intro x hx
        have h0 : 0 < w.length := by rw [hwf.1]; omega
        have := henc.1 (w[0]'h0) (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp⟩)
        rw [← this]; exact hwf.2 x hx _ (List.getElem_mem _)
      obtain ⟨dv, hdv⟩ : ∃ dv : alloc.vec.Vec Std.U8, dv.val = data.val :=
        ⟨alloc.vec.Vec.from data.val (by simp), by simp⟩
      have hencd : Encodes w min.val (canon data.length min.val) dv.val := by rw [hdv]; exact henc
      apply WP.spec_bind (decode_complete hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 root
        (alloc.vec.Vec.deref cs) w hw hwf hmds (by intro c hc; exact hck c (by simpa using hc))
        (by simp only [basic.deref_val]; rw [hidx']; exact List.Nodup.of_map _ hnd)
        (by
          have := congrArg List.length hidx'
          simp only [List.length_map] at this
          simp only [basic.deref_length, alloc.vec.Vec.length]
          simp only [Slice.length] at hcnt; omega) _ hwid hsl hfit dv hencd
        (fun s hs => ((hroot s hs).1).symm))
      rintro r rfl
      simp only []
      rw [vec_index_full, slice_index_full]
      step*
      rw [CommonwareVerification.slice_eq_u8_ok]
      simp [Slice.eq_iff, hdv]

end commonware_verification_coding.formal.correct
