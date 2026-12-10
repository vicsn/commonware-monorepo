module

public import CommonwareCoding.Correct

/-! # All or nothing

Proves `decoding_is_all_or_nothing` of `coding/src/reed_solomon/formal/claims.rs`. Checked; nothing
here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.allornothing
open collect steps modelspec layout decodespec decodemain encodespec unique agree complete correct

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (vf : P → Std.U32 → Digest → Digest → Bool)
  (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))

/-- What `breaks` not holding says about a chunk: if its index is in range, its digest is the one
the commitment holds there unless its opening fails, and its shard is the codeword's shard if the
digests agree. -/
def Holds (root : Digest) (committed : Bool) (shards : List Shard) (digests : List Digest)
    (chunk : rules.Chunk Shard P) : Prop :=
  ∀ (h1 : chunk.index.val < shards.length) (h2 : chunk.index.val < digests.length),
    (hs f chunk.shard ≠ digests[chunk.index.val] →
      ¬ (committed = true ∧ ∀ x : Std.U32, x.val = chunk.index.val →
        vf chunk.proof x (hs f chunk.shard) root = true)) ∧
    (hs f chunk.shard = digests[chunk.index.val] → chunk.shard = shards[chunk.index.val])

include hf hvf in
theorem breaks_spec (root : Digest) (committed : Bool) (shards : Slice Shard)
    (digests : Slice Digest) (chunk : rules.Chunk Shard P) :
    formal.claims.terms.breaks hi ci model root committed shards digests chunk ⦃ r =>
      r = false → Holds f vf root committed shards.val digests.val chunk ⦄ := by
  unfold formal.claims.terms.breaks
  step*
  · intro _ h1 h2; exfalso
    have : index ≥ shards.len := by assumption
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    scalar_tac
  · intro _ h1 h2; exfalso
    have : index ≥ digests.len := by assumption
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    scalar_tac
  · have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    have hil1 : index.val < shards.val.length := by
      have : ¬ index ≥ shards.len := by assumption
      scalar_tac
    have hil2 : index.val < digests.val.length := by
      have : ¬ index ≥ digests.len := by assumption
      scalar_tac
    rw [hf, slice_index_ok digests index hil2]
    step*
    rw [checkbinds.array_ne_ok]
    simp only [hvf]
    step*
    · intro hr h1 h2
      have hne : f (alloc.vec.Vec.deref chunk.shard) ≠ digests.val[index.val] := by
        have : decide (f (alloc.vec.Vec.deref chunk.shard) ≠ digests.val[index.val]) = true := by
          assumption
        simpa using this
      refine ⟨fun _ ⟨_, hv⟩ => ?_, fun h => ?_⟩
      · have := hv i2 (by rw [i2_post]; scalar_tac)
        rw [this] at hr; cases hr
      · exfalso; apply hne; simp only [hiv]; exact h
    · intro _ h1 h2
      have hne : f (alloc.vec.Vec.deref chunk.shard) ≠ digests.val[index.val] := by
        have : decide (f (alloc.vec.Vec.deref chunk.shard) ≠ digests.val[index.val]) = true := by
          assumption
        simpa using this
      refine ⟨fun _ ⟨h, _⟩ => (by cases h), fun h => ?_⟩
      exfalso; apply hne; simp only [hiv]; exact h
    · have heq : f (alloc.vec.Vec.deref chunk.shard) = digests.val[index.val] := by
        have : ¬ decide (f (alloc.vec.Vec.deref chunk.shard) ≠ digests.val[index.val]) = true := by
          assumption
        simpa using this
      rw [vec_ne_ok]
      simp only [WP.spec_ok]
      intro hr h1 h2
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso; apply h; simp only [← hiv]; exact heq
      · simp only [decide_eq_false_iff_not, not_not] at hr
        simp only [← hiv]; rw [hr, v_post]

include hf hvf in
theorem binding_loop_spec (root : Digest) (chunks : Slice (rules.Chunk Shard P))
    (shards : alloc.vec.Vec Shard) (digests : alloc.vec.Vec Digest) (committed : Bool)
    (i : Std.Usize) :
    formal.claims.terms.binding_broken_loop hi ci model.words model.hasher model.commitment root
      chunks shards digests committed i ⦃ r => r = false →
        ∀ j (hj : j < chunks.length), i.val ≤ j →
          Holds f vf root committed shards.val digests.val chunks.val[j] ⦄ := by
  unfold formal.claims.terms.binding_broken_loop
  have hm : ({ words := model.words, hasher := model.hasher, commitment := model.commitment } :
      formal.environment.model.Model H C) = model := rfl
  step*
  · apply WP.spec_bind (breaks_spec hi ci model f hf vf hvf root committed
      (alloc.vec.Vec.deref shards) (alloc.vec.Vec.deref digests) c)
    intro b hb
    by_cases hbt : b = true
    · simp [hbt]
    · simp only [hbt, Bool.false_eq_true, ite_false]
      have hb' := hb (by simpa using hbt)
      step*
      by_cases hji : j = i.val
      · subst hji; rw [← c_post]; simpa using hb'
      · exact r_post r_post1 j j_post (by omega)
termination_by chunks.length - i.val
decreasing_by all_goals scalar_tac

include hf hvf in
theorem binding_spec (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
    (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))
    (pv : T → Std.U32 → Option P) (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))
    (total min : Std.U16) (hval : 0 < min.val ∧ min.val < total.val)
    (hmds : MDS (table model) total.val min.val) (root : Digest) (d : alloc.vec.Vec Std.U8)
    (chunks : Slice (rules.Chunk Shard P)) (w : List Shard) (hw : w ∈ table model)
    (hwf : WF w total.val) (sl : Nat) (hsl : sl ≤ 4294967295)
    (hfit : total.val * sl ≤ Usize.max / 2) (henc : Encodes w min.val sl d.val)
    (hroot : ∀ s : Slice Digest, s.val = w.map (hs f) → rt (bd s) = root) :
    formal.claims.terms.binding_broken hi ci model total min root (alloc.vec.Vec.deref d) chunks
      ⦃ r => r = false → ∀ j (hj : j < chunks.length),
        Holds f vf root true w (w.map (hs f)) chunks.val[j] ⦄ := by
  unfold formal.claims.terms.binding_broken
  apply WP.spec_bind (encode_decoded hi ci model f hf bd hbd rt hrt pv hpv total min hval hmds d w
    hw hwf sl hsl hfit henc)
  intro r hr
  rcases hr with hr | ⟨c, ch, hr, hsh, -⟩
  · subst hr; simp
  subst hr
  simp only []
  apply WP.spec_bind (shards_of_spec (alloc.vec.Vec.deref ch))
  intro shards hshards
  have hsw : shards.val = w := by rw [hshards, ← hsh]; simp
  apply WP.spec_bind (hash_many.spec hi ci model f hf (alloc.vec.Vec.deref shards))
  intro digests hdig
  have hdw : digests.val = w.map (hs f) := by rw [hdig]; simp [hsw, hs]
  apply WP.spec_bind (Pₘ := fun t => t = bd (alloc.vec.Vec.deref digests)) (by rw [hbd]; simp)
  rintro _ rfl
  apply WP.spec_bind (Pₘ := fun t => t = rt (bd (alloc.vec.Vec.deref digests))) (by rw [hrt]; simp)
  rintro _ rfl
  have hc : rt (bd (alloc.vec.Vec.deref digests)) = root := hroot _ (by simp [hdw])
  rw [basic.array_eq_ok, hc]
  simp only [decide_true]
  apply WP.spec_bind (Pₘ := fun x => x = true) (by simp)
  rintro _ rfl
  apply WP.spec_mono (binding_loop_spec hi ci model f hf vf hvf root chunks shards digests true 0#usize)
  intro r hr hf' j hj
  have := hr hf' j hj (by simp)
  rw [hsw, hdw] at this
  exact this

end

attribute [local step] mds_spec

theorem decoding_is_all_or_nothing_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.TwoDecodes P)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.decoding_is_all_or_nothing hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, a, b⟩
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
  unfold formal.claims.decoding_is_all_or_nothing
  dsimp only
  generalize alloc.vec.Vec.deref a = a
  generalize alloc.vec.Vec.deref b = b
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  step*
  have hmds : MDS (table model) total.val min.val := by
    have := b2_post (by assumption)
    have e1 : i.val = total.val := by rw [i_post]; scalar_tac
    have e2 : i1.val = min.val := by rw [i1_post]; scalar_tac
    rw [e1, e2] at this; simpa [table] using this
  have hcnt : min.val ≤ b.length := by
    have : ¬ b.len < i3 := by assumption
    have e3 : i3.val = min.val := by rw [i3_post]; scalar_tac
    scalar_tac
  have hnd : (b.val.map (fun c => c.index)).Nodup := by
    have := b3_post.1 (by assumption)
    simpa [v_post] using this
  apply WP.spec_bind (check_all_spec hi ci model f hf lv hlv vf hvf total root a)
  intro oa hoa
  apply WP.spec_bind (check_all_spec hi ci model f hf lv hlv vf hvf total root b)
  intro ob hob
  cases oa with
  | none => simp
  | some x =>
  cases ob with
  | none => simp
  | some y =>
  obtain ⟨hxl, hx⟩ := hoa
  obtain ⟨hyl, hy⟩ := hob
  simp only []
  apply WP.spec_bind (decode_sound hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 root
    (alloc.vec.Vec.deref x) (checked_digests f lv vf total root a x hxl hx))
  intro r hr
  cases r with
  | Err e => simp
  | Ok data =>
  obtain ⟨w, hw, hwf, sl, hsl, hfit, henc, hroot⟩ := hr data rfl
  simp only []
  obtain ⟨r1, hdy, -⟩ := exists_of_spec (decode_sound hi ci model f hf bd hbd rt hrt total min
    hval.1 hval.2 root (alloc.vec.Vec.deref y) (checked_digests f lv vf total root b y hyl hy))
  -- if every shard of b holds, b decodes to data
  have hyl' : y.val.length = b.val.length := hyl
  have key : (∀ j (hj : j < b.length), Holds f vf root true w (w.map (hs f)) b.val[j]) →
      r1 = .Ok data := by
    intro hall
    have hwid : ∀ x ∈ w, x.length = sl := by
      intro x hx
      have h0 : 0 < w.length := by rw [hwf.1]; omega
      have := henc.1 (w[0]'h0) (by rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩)
      rw [← this]; exact hwf.2 x hx _ (List.getElem_mem _)
    have hon : ∀ c ∈ (alloc.vec.Vec.deref y).val, OnWord f root total.val w c := by
      intro c hc
      simp only [basic.deref_val] at hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hjb : j < b.length := by simp only [Slice.length]; omega
      have hcp := hy j hjb hj
      obtain ⟨hcd, hcr, hcs, hci⟩ := checkP_digest f lv vf _ _ _ _ _ _ _ hcp
      unfold checkP at hcp
      split_ifs at hcp with hc1 hc2 hc3 hc4 hc5
      all_goals try (injection hcp; done)
      have hidx : (b.val[j]).index.val < total.val := by omega
      have hwl : (b.val[j]).index.val < w.length := by rw [hwf.1]; exact hidx
      have hml : (b.val[j]).index.val < (w.map (hs f)).length := by simp; exact hwl
      obtain ⟨h1, h2⟩ := hall j hjb hwl hml
      have heq : hs f (b.val[j]).shard = (w.map (hs f))[(b.val[j]).index.val] := by
        by_contra hne
        apply h1 hne
        refine ⟨rfl, fun x hx => ?_⟩
        have : x = UScalar.cast .U32 (b.val[j]).index := by
          apply UScalar.eq_of_val_eq; rw [hx]; scalar_tac
        rw [this]; exact hc5
      have hsh := h2 heq
      refine ⟨hcr, by rw [hci]; exact hidx, ?_, hcd⟩
      rw [hci, hcs, hsh, List.getElem?_eq_getElem hwl]
    obtain ⟨dv, hdv, hdv2⟩ := exists_of_spec (decode_complete hi ci model f hf bd hbd rt hrt total min
      hval.1 hval.2 root (alloc.vec.Vec.deref y) w hw hwf hmds hon
      (by
        have : (alloc.vec.Vec.deref y).val.map (fun c => c.index) = b.val.map (fun c => c.index) := by
          apply List.ext_getElem
          · simp [hyl']
          · intro j h1 h2
            simp only [basic.deref_val, List.getElem_map]
            exact (checkP_digest f lv vf _ _ _ _ _ _ _ (hy j (by simp at h2; exact h2) (by simpa using h1))).2.2.2
        rw [this]; exact hnd)
      (by simp only [basic.deref_length, alloc.vec.Vec.length]; simp only [Slice.length] at hcnt; omega)
      sl hwid hsl hfit data henc hroot)
    rw [hdy] at hdv
    simp only [Result.ok.injEq] at hdv
    rw [hdv, hdv2]
  rw [hdy]
  apply WP.spec_bind (Pₘ := fun v => v = r1) (by simp)
  intro v hv
  rw [hv]
  cases r1 with
  | Ok other =>
    simp only []
    rw [vec_eq_ok]
    by_cases ho : other = data
    · simp [ho]
    · simp only [ho, decide_false]
      step*
      apply WP.spec_mono (binding_spec hi ci model f hf vf hvf bd hbd rt hrt pv hpv total min hval hmds
        root data b w hw hwf sl hsl hfit henc hroot)
      intro rb hrb
      by_contra hne
      have := key (hrb (by simpa using hne))
      injection this with this
      exact ho this
  | Err e =>
    simp only []
    apply WP.spec_mono (binding_spec hi ci model f hf vf hvf bd hbd rt hrt pv hpv total min hval hmds
      root data b w hw hwf sl hsl hfit henc hroot)
    intro rb hrb
    by_contra hne
    have := key (hrb (by simpa using hne))
    injection this

end commonware_verification_coding.formal.allornothing
