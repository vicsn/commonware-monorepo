module

public import CommonwareCoding.Unique
public import CommonwareCoding.CheckBinds

/-! # Agreement and the malicious encoder

Proves `forged_codeword_fails` and `decodes_agree` of
`coding/src/reed_solomon/formal/claims.rs`. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.agree
open collect steps modelspec layout decodespec decodemain encodespec unique

theorem slice_vec_eq_ok (a b : Slice Shard) :
    core.slice.cmp.PartialEqSlice.eq (core.cmp.PartialEqVec core.cmp.PartialEqU8) a b =
      ok (decide (a = b)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  by_cases hl : a.length = b.length
  · simp only [hl, ite_true]
    refine (basic.allM_zip_eq _ ?_ a.val b.val hl).trans ?_
    · intro x y
      simp only [core.cmp.PartialEqVec, vec_ne_ok]
      by_cases hxy : x = y <;> simp [hxy]
    · simp [Slice.eq_iff]
  · simp only [hl, ite_false]
    have : a ≠ b := fun h => hl (by rw [h])
    simp [this]

theorem slice_digest_ne_ok (a b : Slice Digest) :
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8))
      a b = ok (decide (a ≠ b)) := by
  have heq : core.slice.cmp.PartialEqSlice.eq
      (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) a b = ok (decide (a = b)) := by
    unfold core.slice.cmp.PartialEqSlice.eq
    by_cases hl : a.length = b.length
    · simp only [hl, ite_true]
      refine (basic.allM_zip_eq _ ?_ a.val b.val hl).trans ?_
      · intro x y
        simp only [Array.Insts.CoreCmpPartialEqArray, checkbinds.array_ne_ok]
        by_cases hxy : x = y <;> simp [hxy]
      · simp [Slice.eq_iff]
    · simp only [hl, ite_false]
      have : a ≠ b := fun h => hl (by rw [h])
      simp [this]
  simp only [core.cmp.impls.PartialEqShared.ne, Slice.Insts.CoreCmpPartialEqSlice,
    core.cmp.PartialEq.ne.trait_default]
  have := core.cmp.PartialEq.ne.default.spec
    (core.slice.cmp.PartialEqSlice.eq (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)) a b
    (by rw [heq]; simp)
  apply eq_of_spec
  apply WP.spec_mono this
  intro r hr
  by_cases h : a = b <;> simp_all

theorem vec_index_full {α : Type _} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice α) v () =
      ok (alloc.vec.Vec.deref v) := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref]
  rw [Slice.eq_iff]; simp [alloc.vec.Vec.val]

theorem slice_index_full {α : Type _} (v : Slice α) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice α) v () = ok v := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index]

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

include hf in
theorem hash_collision_eq (a b : Shard) :
    formal.claims.terms.hash_collision hi model a b =
      ok (decide (a ≠ b ∧ f (alloc.vec.Vec.deref a) = f (alloc.vec.Vec.deref b))) := by
  unfold formal.claims.terms.hash_collision
  rw [checkbinds.vec_shared_ne_ok]
  by_cases h : a = b
  · simp [h]
  · simp [h, basic.collides_ok hi model.hasher f hf]

include hbd hrt in
theorem root_collision_eq (a b : Slice Digest) :
    formal.claims.terms.root_collision ci model a b =
      ok (decide (a ≠ b ∧ rt (bd a) = rt (bd b))) := by
  unfold formal.claims.terms.root_collision
  rw [slice_digest_ne_ok]
  by_cases h : a = b
  · simp [h]
  · simp [h, hbd, hrt, basic.array_eq_ok]

include hf in
theorem shards_collide_loop_true (a b : Slice Shard) (i : Std.Usize) (j : Nat) (hij : i.val ≤ j)
    (hja : j < a.length) (hjb : j < b.length) (hne : a.val[j] ≠ b.val[j])
    (heq : hs f a.val[j] = hs f b.val[j]) :
    formal.claims.terms.shards_collide_loop hi model a b i ⦃ r => r = true ⦄ := by
  unfold formal.claims.terms.shards_collide_loop
  step*
  · rw [hash_collision_eq hi model f hf]
    by_cases hc : i.val = j
    · have e1 : v = a.val[j] := by rw [v_post]; simp [hc]
      have e2 : v1 = b.val[j] := by rw [v1_post]; simp [hc]
      have : decide (v ≠ v1 ∧
          f (alloc.vec.Vec.deref v) = f (alloc.vec.Vec.deref v1)) = true := by
        simp only [e1, e2, ne_eq, decide_eq_true_eq]
        exact ⟨hne, heq⟩
      rw [this]; step*
    · step*
termination_by j - i.val
decreasing_by all_goals scalar_tac

include hf hbd hrt in
/-- If a codeword of the table encodes `d` under `root` and `values` has the commitment `root`
too, `collide_with` holds. -/
theorem collide_with_true (pv : T → Std.U32 → Option P)
    (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))
    (total min : Std.U16) (hval : 0 < min.val ∧ min.val < total.val)
    (hmds : MDS (table model) total.val min.val) (root : Digest) (d : alloc.vec.Vec Std.U8)
    (values : Slice Shard) (w : List Shard) (hw : w ∈ table model) (hwf : WF w total.val)
    (sl : Nat) (hsl : sl ≤ 4294967295) (hfit : total.val * sl ≤ Usize.max / 2)
    (henc : Encodes w min.val sl d.val)
    (hroot : ∀ s : Slice Digest, s.val = w.map (hs f) → rt (bd s) = root)
    (hvroot : ∀ s : Slice Digest, s.val = values.val.map (hs f) → rt (bd s) = root)
    (hvl : values.length = total.val) :
    formal.claims.terms.collide_with hi ci model total min (alloc.vec.Vec.deref d) values
      ⦃ r => r = true ⦄ := by
  unfold formal.claims.terms.collide_with
  apply WP.spec_bind (encode_main hi ci model f hf bd hbd rt hrt pv hpv total min hval.1 hval.2
    (alloc.vec.Vec.deref d))
  intro r1 ⟨hok, herr⟩
  have hdlen : (alloc.vec.Vec.deref d).length = d.length := by simp
  have hcanon : canon (alloc.vec.Vec.deref d).length min.val = sl := by rw [hdlen]; exact henc.2.2.1
  have hk : min.val * sl ≤ total.val * sl := Nat.mul_le_mul_right _ (by omega)
  have hsl0 : 0 < sl := by
    have := (canon_spec d.length min.val hval.1).2.2.1; rw [henc.2.2.1] at this; exact this
  cases r1 with
  | Err e =>
    rcases herr e rfl with h | h | h | h | h | h | h
    · subst h; simp
    · exfalso; have := henc.2.1; rw [hdlen] at h
      have : d.length = d.val.length := rfl; omega
    · exfalso; have := henc.2.2.2.1; rw [hdlen] at h
      have : d.length = d.val.length := rfl; omega
    · exfalso; rw [hcanon] at h; omega
    · exfalso; rw [hcanon] at h; omega
    · exfalso; rw [hcanon] at h
      exact h w hw hwf (by simpa using henc)
    · exfalso; rw [hcanon] at h
      obtain ⟨w0, hw0, hwf0, htk, hnw⟩ := h
      have := eq_of_take model total.val min.val hmds (by omega) w w0 hw hw0 hwf hwf0
        (htk w (by simpa using henc))
      subst this
      exact hnw henc.1
  | Ok p =>
    obtain ⟨c, chunks⟩ := p
    obtain ⟨w', hw', hwf', henc', -, -, hcl, hcj, -⟩ := hok c chunks rfl
    rw [hcanon] at henc'
    have hww := same_word model total.val min.val sl hmds (by omega) hsl0 w w' hw hw' hwf hwf'
      d.val (by simpa using henc) (by simpa using henc')
    subst hww
    show (do
      let shards ← formal.environment.harness.shards_of (alloc.vec.Vec.deref chunks)
      _) ⦃ r => r = true ⦄
    apply WP.spec_bind (shards_of_spec (alloc.vec.Vec.deref chunks))
    intro shards hshards
    have hsw : shards.val = w := by
      rw [hshards]
      apply List.ext_getElem
      · simp [hcl, hwf]
      · intro j h1 h2
        simp only [basic.deref_val, List.getElem_map]
        have := (hcj j (by simpa using h1)).2
        rw [List.getElem?_eq_getElem h2] at this
        injection this with this; exact this.symm
    simp only [vec_index_full, slice_index_full, slice_vec_eq_ok]
    step*
    have hne : alloc.vec.Vec.deref shards ≠ values := by
      intro h; rename_i hb _; simp [h] at hb
    have hv : (alloc.vec.Vec.deref v).val = w.map (hs f) := by simp [v_post, hsw, hs]
    have hv1 : (alloc.vec.Vec.deref v1).val = values.val.map (hs f) := by simp [v1_post, hs]
    rw [root_collision_eq ci model bd hbd rt hrt]
    by_cases hd : alloc.vec.Vec.deref v = alloc.vec.Vec.deref v1
    · have hdec : decide (alloc.vec.Vec.deref v ≠ alloc.vec.Vec.deref v1 ∧
          rt (bd (alloc.vec.Vec.deref v)) = rt (bd (alloc.vec.Vec.deref v1))) = false := by
        simp [hd]
      rw [hdec]
      step*
      unfold formal.claims.terms.shards_collide
      -- the first position where the shards differ has equal digests
      have hlen : w.length = values.val.length := by rw [hwf]; exact hvl.symm
      have hdiff : ∃ j, ∃ (h1 : j < w.length) (h2 : j < values.val.length), w[j] ≠ values.val[j] := by
        by_contra hc
        push Not at hc
        apply hne
        rw [Slice.eq_iff]; simp only [basic.deref_val, hsw]
        exact List.ext_getElem hlen (fun j h1 h2 => hc j h1 h2)
      obtain ⟨j, h1, h2, hj⟩ := hdiff
      have hmap : w.map (hs f) = values.val.map (hs f) := by rw [← hv, ← hv1, hd]
      have hhj : hs f w[j] = hs f values.val[j] := by
        have := congrArg (fun l => l[j]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
          Option.map_some] at this
        injection this
      apply WP.spec_mono (shards_collide_loop_true hi model f hf (alloc.vec.Vec.deref shards) values
        0#usize j (by simp) (by simp [hsw]; exact h1) h2 (by simpa [hsw] using hj)
        (by simpa [hsw] using hhj))
      intro r hr; exact hr
    · have h1 := hroot _ hv
      have h2 := hvroot _ hv1
      have hdec : decide (alloc.vec.Vec.deref v ≠ alloc.vec.Vec.deref v1 ∧
          rt (bd (alloc.vec.Vec.deref v)) = rt (bd (alloc.vec.Vec.deref v1))) = true := by
        simp [hd, h1, h2]
      rw [hdec]; simp

theorem checkP_digest {P : Type _} (lv : P → Std.U32) (vf : P → Std.U32 → Digest → Digest → Bool)
    (total : Std.U16) (commitment : Digest) (index : Std.U16) (shard : Shard) (sidx : Std.U16)
    (proof : P) (c : rules.Checked Digest Shard)
    (h : checkP f lv vf total commitment index shard sidx proof = .Ok c) :
    c.digest = hs f c.shard ∧ c.root = commitment ∧ c.shard = shard ∧ c.index = index := by
  unfold checkP at h
  split_ifs at h
  all_goals (injection h with h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩)

include hf in
theorem open_at_loop_spec (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (pv : T → Std.U32 → Option P) (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))
    (total : Std.U16) (tree : T) (root : Digest) (values : Slice Shard) (indices : Slice Std.U16)
    (checked : alloc.vec.Vec (rules.Checked Digest Shard))
    (hck : ∀ c ∈ checked.val, c.digest = hs f c.shard) (i : Std.Usize)
    (hcl : checked.val.length ≤ i.val) :
    formal.environment.harness.open_at_loop hi ci model total tree root values indices checked i ⦃ r =>
      ∀ cs, r = some cs → ∀ c ∈ cs.val, c.digest = hs f c.shard ⦄ := by
  unfold formal.environment.harness.open_at_loop
  simp only [hpv]
  step*
  · rw [check_eq hi ci model f hf lv hlv vf hvf]
    cases hc : checkP f lv vf total root index v index proof with
    | Err e => step*
    | Ok c =>
        have hcd := (checkP_digest f lv vf total root index v index proof c hc).1
        step*
        · intro c' hc'
          rw [checked1_post] at hc'
          rcases List.mem_append.1 hc' with h | h
          · exact hck c' h
          · simp at h; rw [h]; exact hcd
        · rw [checked1_post, i6_post]; simp; omega
termination_by indices.length - i.val
decreasing_by all_goals scalar_tac

include hf hbd hrt in
/-- Encoding data that some codeword of the table encodes either has no opening or returns that
codeword. -/
theorem encode_decoded (pv : T → Std.U32 → Option P)
    (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))
    (total min : Std.U16) (hval : 0 < min.val ∧ min.val < total.val)
    (hmds : MDS (table model) total.val min.val) (d : alloc.vec.Vec Std.U8)
    (w : List Shard) (hw : w ∈ table model) (hwf : WF w total.val)
    (sl : Nat) (hsl : sl ≤ 4294967295) (hfit : total.val * sl ≤ Usize.max / 2)
    (henc : Encodes w min.val sl d.val) :
    rules.encode (MB hi ci) SP model total min (alloc.vec.Vec.deref d) ⦃ r =>
      r = .Err .InvalidProof ∨ ∃ c chunks, r = .Ok (c, chunks) ∧
        chunks.val.map (fun x => x.shard) = w ∧
        ∀ s : Slice Digest, s.val = w.map (hs f) → c = rt (bd s) ⦄ := by
  apply WP.spec_mono (encode_main hi ci model f hf bd hbd rt hrt pv hpv total min hval.1 hval.2
    (alloc.vec.Vec.deref d))
  intro r1 ⟨hok, herr⟩
  have hdlen : (alloc.vec.Vec.deref d).length = d.length := by simp
  have hcanon : canon (alloc.vec.Vec.deref d).length min.val = sl := by rw [hdlen]; exact henc.2.2.1
  have hk : min.val * sl ≤ total.val * sl := Nat.mul_le_mul_right _ (by omega)
  have hsl0 : 0 < sl := by
    have := (canon_spec d.length min.val hval.1).2.2.1; rw [henc.2.2.1] at this; exact this
  cases r1 with
  | Err e =>
    left
    rcases herr e rfl with h | h | h | h | h | h | h
    · rw [h]
    · exfalso; have := henc.2.1; rw [hdlen] at h
      have : d.length = d.val.length := rfl; omega
    · exfalso; have := henc.2.2.2.1; rw [hdlen] at h
      have : d.length = d.val.length := rfl; omega
    · exfalso; rw [hcanon] at h; omega
    · exfalso; rw [hcanon] at h; omega
    · exfalso; rw [hcanon] at h
      exact h w hw hwf (by simpa using henc)
    · exfalso; rw [hcanon] at h
      obtain ⟨w0, hw0, hwf0, htk, hnw⟩ := h
      have := eq_of_take model total.val min.val hmds (by omega) w w0 hw hw0 hwf hwf0
        (htk w (by simpa using henc))
      subst this
      exact hnw henc.1
  | Ok p =>
    right
    obtain ⟨c, chunks⟩ := p
    obtain ⟨w', hw', hwf', henc', -, -, hcl, hcj, hroot'⟩ := hok c chunks rfl
    rw [hcanon] at henc'
    have hww := same_word model total.val min.val sl hmds (by omega) hsl0 w w' hw hw' hwf hwf'
      d.val (by simpa using henc) (by simpa using henc')
    subst hww
    refine ⟨c, chunks, rfl, ?_, fun s hs => (hroot' s hs).1⟩
    apply List.ext_getElem
    · simp [hcl, hwf]
    · intro j h1 h2
      simp only [List.getElem_map]
      have := (hcj j (by simpa using h1)).2
      rw [List.getElem?_eq_getElem h2] at this
      injection this with this; exact this.symm

end

attribute [local step] mds_spec

theorem checked_digests {P : Type _} (f : Slice Std.U8 → Digest) (lv : P → Std.U32)
    (vf : P → Std.U32 → Digest → Digest → Bool) (total : Std.U16) (root : Digest)
    (chunks : Slice (rules.Chunk Shard P)) (cs : alloc.vec.Vec (rules.Checked Digest Shard))
    (hcsl : cs.length = chunks.length)
    (hcs : ∀ i (h1 : i < chunks.length) (h2 : i < cs.length),
      checkP f lv vf total root chunks.val[i].index chunks.val[i].shard chunks.val[i].index
        chunks.val[i].proof = .Ok cs.val[i]) :
    ∀ c ∈ (alloc.vec.Vec.deref cs).val, c.digest = hs f c.shard := by
  intro c hc
  simp only [basic.deref_val] at hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  exact (checkP_digest f lv vf _ _ _ _ _ _ _ (hcs j (by simp only [alloc.vec.Vec.length] at hcsl; omega) hj)).1

theorem forged_codeword_fails_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.ForgedCodewordFails)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.forged_codeword_fails hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, values, indices⟩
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
  unfold formal.claims.forged_codeword_fails
  dsimp only
  generalize alloc.vec.Vec.deref values = values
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
  have hvl : values.length = total.val := by
    have : ¬ (values.len != i3) = true := by assumption
    simp only [bne_iff_ne, ne_eq, not_not] at this
    have := congrArg UScalar.val this
    rw [i3_post] at this; simp at this; scalar_tac
  apply WP.spec_bind (Pₘ := fun t => t = bd (alloc.vec.Vec.deref digests)) (by rw [hbd]; simp)
  rintro _ rfl
  apply WP.spec_bind (Pₘ := fun t => t = rt (bd (alloc.vec.Vec.deref digests))) (by rw [hrt]; simp)
  rintro _ rfl
  have hvroot : ∀ sd : Slice Digest, sd.val = values.val.map (hs f) →
      rt (bd sd) = rt (bd (alloc.vec.Vec.deref digests)) := by
    intro sd hsd
    have : sd = alloc.vec.Vec.deref digests := by rw [Slice.eq_iff, hsd]; simp [digests_post, hs]
    rw [this]
  apply WP.spec_bind (open_at_loop_spec hi ci model f hf lv hlv vf hvf pv hpv total _ _ values
    indices (alloc.vec.Vec.new _) (by simp) 0#usize (by simp))
  intro o ho
  cases o with
  | none => simp
  | some cs =>
    simp only []
    apply WP.spec_bind (decode_sound hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 _
      (alloc.vec.Vec.deref cs) (by simpa using ho cs rfl))
    intro r hr
    cases r with
    | Err e => simp
    | Ok d =>
      obtain ⟨w, hw, hwf, sl, hsl, hfit, henc, hroot⟩ := hr d rfl
      simp only []
      exact collide_with_true hi ci model f hf bd hbd rt hrt pv hpv total min hval hmds _ d values w
        hw hwf sl hsl hfit henc hroot hvroot hvl

theorem decodes_agree_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.TwoDecodes P)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.decodes_agree hi ci model input = ok true := by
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
  unfold formal.claims.decodes_agree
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
  apply WP.spec_bind (check_all_spec hi ci model f hf lv hlv vf hvf total root a)
  intro oa hoa
  apply WP.spec_bind (check_all_spec hi ci model f hf lv hlv vf hvf total root b)
  intro ob hob
  cases oa with
  | none => simp
  | some ca =>
  cases ob with
  | none => simp
  | some cb =>
  obtain ⟨hcal, hca⟩ := hoa
  obtain ⟨hcbl, hcb⟩ := hob
  simp only []
  apply WP.spec_bind (decode_sound hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 root
    (alloc.vec.Vec.deref ca) (checked_digests f lv vf total root a ca hcal hca))
  intro r hr
  apply WP.spec_bind (decode_sound hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 root
    (alloc.vec.Vec.deref cb) (checked_digests f lv vf total root b cb hcbl hcb))
  intro r1 hr1
  cases r with
  | Err e => simp
  | Ok x =>
  cases r1 with
  | Err e => simp
  | Ok y =>
  obtain ⟨w1, hw1, hwf1, sl1, hsl1, hfit1, henc1, hroot1⟩ := hr x rfl
  obtain ⟨w2, hw2, hwf2, sl2, hsl2, hfit2, henc2, hroot2⟩ := hr1 y rfl
  simp only [vec_eq_ok]
  by_cases hxy : x = y
  · simp [hxy]
  simp only [hxy, decide_false]
  step*
  unfold formal.claims.terms.collide formal.claims.terms.unopened
  apply WP.spec_bind (Pₘ := fun _ => True)
  · apply WP.spec_bind (encode_decoded hi ci model f hf bd hbd rt hrt pv hpv total min hval hmds x w1
      hw1 hwf1 sl1 hsl1 hfit1 henc1)
    intro r _
    rcases r with p | e
    · simp
    · cases e <;> simp
  intro bx _
  by_cases hbx : bx = true
  · simp [hbx]
  rw [if_neg hbx]
  apply WP.spec_bind (encode_decoded hi ci model f hf bd hbd rt hrt pv hpv total min hval hmds y w2
    hw2 hwf2 sl2 hsl2 hfit2 henc2)
  intro e2 he2
  rcases he2 with he2 | ⟨c2, ch2, he2, hsh2, -⟩
  · subst he2; simp
  subst he2
  simp only []
  apply WP.spec_bind (shards_of_spec (alloc.vec.Vec.deref ch2))
  intro sh hsh
  have hshw : sh.val = w2 := by rw [hsh, ← hsh2]; simp
  apply collide_with_true hi ci model f hf bd hbd rt hrt pv hpv total min hval hmds root x
    (alloc.vec.Vec.deref sh) w1 hw1 hwf1 sl1 hsl1 hfit1 henc1 hroot1 ?_ (by simp [hshw, hwf2])
  intro sd hsd
  apply hroot2; simpa [hshw] using hsd

end commonware_verification_coding.formal.agree
