module

public import CommonwareCoding.DecodeMain

/-! # What encode returns

`encode` of `rules.rs` on the model. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.encodespec
open collect steps modelspec layout decodespec decodemain

theorem encode_loop0_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (m : Std.Usize) (shards recs : alloc.vec.Vec Shard)
    (j : Std.Usize) (orig : List Shard) (hrec : recs.length = m.val) (hjm : j.val ≤ m.val)
    (hroom : orig.length + m.val < Usize.max)
    (hs : shards.val = orig ++ recs.val.take j.val) :
    rules.encode_loop0 (MB hi ci) m shards recs j ⦃ r => r.val = orig ++ recs.val ⦄ := by
  unfold rules.encode_loop0
  have hsl : shards.length = orig.length + j.val := by
    simp only [alloc.vec.Vec.length]; rw [hs]; simp [alloc.vec.Vec.length] at hrec; simp; omega
  step*
  · rw [shards1_post, hs, j1_post, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
    simp [t1_post, t_post]
  · have : j.val = m.val := by scalar_tac
    rw [hs, this, ← hrec]; simp [alloc.vec.Vec.length]
termination_by m.val - j.val
decreasing_by all_goals scalar_tac

theorem encode_loop1_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (pv : T → Std.U32 → Option P) (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))
    (n : Std.Usize) (shards : alloc.vec.Vec Shard) (tree : T) (root : Digest)
    (chunks : alloc.vec.Vec (rules.Chunk Shard P)) (i : Std.Usize)
    (hn : n.val ≤ 65535) (hsl : shards.length = n.val) (hin : i.val ≤ n.val)
    (hc : chunks.length = i.val ∧ ∀ j (hj : j < chunks.length), (chunks.val[j]).index.val = j ∧
      shards.val[j]? = some (chunks.val[j]).shard ∧
      ∀ x : Std.U32, x.val = j → pv tree x = some (chunks.val[j]).proof) :
    rules.encode_loop1 (MB hi ci) model n shards tree root chunks i ⦃ r => match r with
      | .Ok p => p.1 = root ∧ p.2.length = n.val ∧ ∀ j (hj : j < p.2.length),
          (p.2.val[j]).index.val = j ∧ shards.val[j]? = some (p.2.val[j]).shard ∧
          ∀ x : Std.U32, x.val = j → pv tree x = some (p.2.val[j]).proof
      | .Err e => e = .InvalidProof ∧ ∃ j < n.val, ∀ x : Std.U32, x.val = j → pv tree x = none ⦄ := by
  unfold rules.encode_loop1
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.prove, hpv]
  obtain ⟨hcl, hc⟩ := hc
  have hcl' : chunks.val.length = i.val := hcl
  step*
  · refine ⟨i.val, by scalar_tac, fun x hx => ?_⟩
    have : x = i1 := by apply UScalar.eq_of_val_eq; rw [hx, i1_post]; scalar_tac
    rw [this]; assumption
  · have hp : pv tree i1 = some proof := by assumption
    refine ⟨by simp only [alloc.vec.Vec.length, chunks1_post, List.length_append, List.length_singleton]; scalar_tac, ?_⟩
    intro j hj
    simp only [alloc.vec.Vec.length, chunks1_post, List.length_append, List.length_singleton] at hj
    by_cases hji : j < i.val
    · simp only [chunks1_post, List.getElem_append_left (show j < chunks.val.length by omega)]
      exact hc j (by simp only [alloc.vec.Vec.length]; omega)
    · have hj' : j = i.val := by omega
      subst hj'
      simp only [chunks1_post, List.getElem_append_right (show chunks.val.length ≤ i.val by omega),
        hcl', Nat.sub_self, List.getElem_cons_zero]
      refine ⟨by rw [i2_post]; scalar_tac, ?_, fun x hx => ?_⟩
      · rw [List.getElem?_eq_getElem (by simp only [alloc.vec.Vec.length] at hsl; scalar_tac), t1_post, t_post]
      · have : x = i1 := by apply UScalar.eq_of_val_eq; rw [hx, i1_post]; scalar_tac
        rw [this]; exact hp
  · have : i.val = n.val := by scalar_tac
    exact ⟨by rw [hcl, this], hc⟩
termination_by n.val - i.val
decreasing_by all_goals scalar_tac

theorem canonical_total (len k : Std.Usize) (hk : 0 < k.val) :
    rules.canonical_shard_len len k ⦃ r => Usize.max ≤ len.val + 4 → Usize.max < r.val * k.val + k.val ⦄ := by
  unfold rules.canonical_shard_len
  step*
  have tail : ∀ prefixed : Std.Usize, (do
      let shard_len ← prefixed / k
      let i1 ← prefixed % k
      let shard_len1 ← if (i1 != 0#usize) = true then shard_len + 1#usize else ok shard_len
      let i2 ← shard_len1 % 2#usize
      if (i2 != 0#usize) = true then
        if shard_len1 < core.num.Usize.MAX then shard_len1 + 1#usize else ok shard_len1
      else ok shard_len1 : Result Std.Usize) ⦃ r => prefixed.val < r.val * k.val + k.val ⦄ := by
    intro prefixed
    step*
    have hq : shard_len.val * k.val + i1.val = prefixed.val := by
      rw [shard_len_post, i1_post]; exact Nat.div_add_mod' _ _
    have hlt : i1.val < k.val := by rw [i1_post]; exact Nat.mod_lt _ hk
    have key : ∀ X : Nat, shard_len.val ≤ X → prefixed.val < X * k.val + k.val := fun X hX => by
      have := Nat.mul_le_mul_right k.val hX; omega
    split
    · step*
      all_goals try (apply key; scalar_tac)
      · have : 0 < i1.val := by
          rename_i h; simp only [bne_iff_ne, ne_eq] at h
          rcases Nat.eq_zero_or_pos i1.val with h' | h'
          · exact absurd (UScalar.eq_of_val_eq (by simpa using h')) h
          · exact h'
        have : i1.val < k.val := by rw [i1_post]; exact Nat.mod_lt _ hk
        by_cases hk1 : k.val = 1
        · omega
        · have : shard_len.val * 2 ≤ prefixed.val := by
            have := Nat.mul_le_mul_left shard_len.val (show 2 ≤ k.val by omega); omega
          scalar_tac
    · step*
  have hP : rules.PREFIX.val = 4 := by unfold rules.PREFIX; rfl
  by_cases hl : len > i
  · simp only [hl, ite_true]
    apply WP.spec_bind (Pₘ := fun x => x = core.num.Usize.MAX) (by simp)
    intro p hp
    apply WP.spec_mono (tail p)
    intro r hr _
    rw [hp] at hr; simpa using hr
  · simp only [hl, ite_false]
    apply WP.spec_bind (Pₘ := fun x => x.val = len.val + 4) (by step*)
    intro p hp
    apply WP.spec_mono (tail p)
    intro r hr h
    omega

attribute [local step] codeword_fits_spec

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))
  (pv : T → Std.U32 → Option P) (hpv : ∀ t i, ci.prove model.commitment t i = ok (pv t i))

/-- What a successful encode returns for `data`. -/
def EncOk (total min : Std.U16) (data : List Std.U8) (root : Digest)
    (chunks : List (rules.Chunk Shard P)) : Prop :=
  ∃ w ∈ table model, WF w total.val ∧ Encodes w min.val (canon data.length min.val) data ∧
    canon data.length min.val ≤ 4294967295 ∧ total.val * canon data.length min.val ≤ Usize.max / 2 ∧
    chunks.length = total.val ∧
    (∀ j (hj : j < chunks.length), (chunks[j]).index.val = j ∧ w[j]? = some (chunks[j]).shard) ∧
    ∀ s : Slice Digest, s.val = w.map (hs f) → root = rt (bd s) ∧
      ∀ j (hj : j < chunks.length), ∀ x : Std.U32, x.val = j → pv (bd s) x = some (chunks[j]).proof

include hf hbd hrt hpv in
theorem encode_main (total min : Std.U16) (h0 : 0 < min.val) (h1 : min.val < total.val)
    (data : Slice Std.U8) :
    rules.encode (MB hi ci) SP model total min data ⦃ r =>
      (∀ root chunks, r = .Ok (root, chunks) →
        EncOk model f bd rt pv total min data.val root chunks.val) ∧
      (∀ e, r = .Err e → e = .InvalidProof ∨ 4294967295 < data.length ∨
        Usize.max ≤ data.length + 4 ∨ 4294967295 < canon data.length min.val ∨
        Usize.max / 2 < total.val * canon data.length min.val ∨
        (∀ w ∈ table model, WF w total.val → ¬ Encodes w min.val (canon data.length min.val) data.val) ∨
        ∃ w0 ∈ table model, WF w0 total.val ∧
          (∀ w, Encodes w min.val (canon data.length min.val) data.val →
            w.take min.val = w0.take min.val) ∧
          ¬ ∀ x ∈ w0, x.length = canon data.length min.val) ⦄ := by
  unfold rules.encode
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq, SP, Shared0SliceU8.Insts.Commonware_verification_codingRulesPayload.remaining]
  step*
  have hnv : n.val = total.val := by rw [n_post]; scalar_tac
  have hkv : k.val = min.val := by rw [k_post]; scalar_tac
  have hlenmax : data.len.val ≤ 4294967295 := by
    have : ¬ data.len > 4294967295#usize := by assumption
    scalar_tac
  have hmax32 : 4294967295 ≤ Usize.max := by scalar_tac
  have hn65 : n.val ≤ 65535 := by scalar_tac
  by_cases hsat : data.len.val + 4 < Usize.max
  · apply WP.spec_bind (canonical_shard_len_spec data.len k (by omega) hsat)
    intro sl hsl
    have hcs := canon_spec data.len.val k.val (by omega)
    step*
    have hb : n.val * sl.val ≤ Usize.max / 2 := b1_post.1 (by assumption)
    have hsm : sl.val ≤ 4294967295 := by
      have : ¬ sl > 4294967295#usize := by assumption
      scalar_tac
    have hksl : k.val * sl.val ≤ n.val * sl.val := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨hroom, heven, hpos, -⟩ := hcs
    rw [← hsl] at hroom hpos
    have hdl : data.length = data.len.val := by simp
    have hdl2 : data.val.length = data.len.val := by simp
    apply WP.spec_bind (prepare_data_spec data k sl (by omega) (by omega) (by omega))
    intro padded hpad
    have hpadl : padded.length = k.val * sl.val := by
      simp only [alloc.vec.Vec.length]; rw [hpad]; simp [layout, be4]; omega
    apply WP.spec_bind (split_spec hi ci model padded k sl hpadl)
    rintro shards ⟨hsk, hsw, hsf⟩
    have hsk' : shards.len = k := by apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using hsk
    simp only [hsk', bne_self_eq_false, Bool.false_eq_true, ite_false]
    -- a codeword that encodes data starts with these shards
    have hstart : ∀ w : List Shard, Encodes w min.val (canon data.length min.val) data.val →
        w.take k.val = shards.val := by
      rintro w ⟨hw1, -, -, -, hw5⟩
      rw [← hkv, hdl, ← hsl] at hw1 hw5
      apply flat_inj _ _ sl.val (by omega) (fun x hx => hw1 x (List.mem_of_mem_take hx)) hsw
      rw [hw5, hsf, hpad]
    apply WP.spec_bind (encode_spec hi ci model k m (alloc.vec.Vec.deref shards) (by scalar_tac))
    intro r hr
    cases r with
    | Err e =>
      simp only [WP.spec_ok]
      refine ⟨fun _ _ h => (nomatch h), fun e' he' => ?_⟩
      right; right; right; right; right; left
      intro w hw hwf henc
      rcases hr with hr | hr
      · simp [hsk] at hr
      · exact hr w hw (by rw [show k.val + m.val = total.val by omega]; exact hwf)
          (by rw [hstart w henc]; simp)
    | Ok rec =>
      obtain ⟨w0, hw0, hwf0, htake0, hrec0⟩ := hr
      have hrecl : rec.length = m.val := by
        simp only [alloc.vec.Vec.length]; rw [hrec0]; simp [hwf0]
      have hrl : rec.len = m := by
        apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using hrecl
      simp only [hrl, bne_self_eq_false, Bool.false_eq_true, ite_false]
      apply WP.spec_bind (encode_loop0_spec hi ci m shards rec 0#usize shards.val hrecl (by simp)
        (by simp only [alloc.vec.Vec.length] at hsk; omega) (by simp))
      intro shards1 hs1
      have hs1w : shards1.val = w0 := by
        rw [hs1, ← List.take_append_drop k.val w0, htake0, hrec0]; simp
      simp only [rules.widths_are]
      apply WP.spec_bind (widths_are_loop_spec hi ci model (alloc.vec.Vec.deref shards1) n sl 0#usize
        (by simp only [basic.deref_length, alloc.vec.Vec.length, hs1w, hwf0]; omega))
      intro bw hbw
      split
      swap
      · simp only [WP.spec_ok]
        refine ⟨fun _ _ h => (nomatch h), fun e' he' => ?_⟩
        right; right; right; right; right; right
        refine ⟨w0, hw0, by rw [← hnv, show n.val = k.val + m.val by omega]; exact hwf0, ?_, ?_⟩
        · intro w henc
          rw [← hkv, hstart w henc, htake0]; simp
        · intro hall
          apply ‹¬bw = true›
          rw [hbw]
          intro j hj _ _
          simp only [basic.deref_val, hs1w] at hj ⊢
          rw [hdl, ← hkv, ← hsl] at hall
          exact hall _ (List.getElem_mem _)
      have hall : ∀ x ∈ w0, x.length = sl.val := by
        have := hbw.mp ‹bw = true›
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj' : j < (alloc.vec.Vec.deref shards1).length := by
          simp only [basic.deref_length, alloc.vec.Vec.length, hs1w]; exact hj
        have := this j hj' (Nat.zero_le _) (by rw [hwf0] at hj; omega)
        simpa [basic.deref_val, hs1w] using this
      apply WP.spec_bind (hash_many_spec hi ci model f hf (alloc.vec.Vec.deref shards1))
      intro digests hdig
      have hdl' : digests.len = n := by
        apply UScalar.eq_of_val_eq
        have hl := congrArg List.length hdig
        simp only [List.length_map, basic.deref_val, hs1w, hwf0] at hl
        have : digests.length = n.val := by show digests.val.length = n.val; omega
        rw [alloc.vec.Vec.len_val]; exact this
      simp only [hdl', bne_self_eq_false, Bool.false_eq_true, ite_false,
        formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.build,
        formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.root,
        hbd, hrt]
      apply WP.spec_bind (Pₘ := fun t => t = bd (alloc.vec.Vec.deref digests)) (by simp)
      rintro _ rfl
      apply WP.spec_bind (Pₘ := fun t => t = rt (bd (alloc.vec.Vec.deref digests))) (by simp)
      rintro _ rfl
      apply WP.spec_mono (encode_loop1_spec hi ci model pv hpv n shards1 (bd (alloc.vec.Vec.deref digests))
        (rt (bd (alloc.vec.Vec.deref digests))) (alloc.vec.Vec.new _) 0#usize hn65
        (by show shards1.val.length = n.val; rw [hs1w, hwf0]; omega) (by simp) (by simp))
      intro r hr
      cases r with
      | Err e =>
        refine ⟨fun _ _ h => (nomatch h), fun e' he' => ?_⟩
        injection he' with he'; subst he'; left; exact hr.1
      | Ok p =>
        obtain ⟨hp1, hp2, hp3⟩ := hr
        refine ⟨fun root chunks hrc => ?_, fun _ h => (nomatch h)⟩
        injection hrc with hrc; subst hrc
        simp only at hp1 hp2 hp3
        have hds : ∀ sd : Slice Digest, sd.val = w0.map (hs f) → sd = alloc.vec.Vec.deref digests := by
          intro sd hsd; rw [Slice.eq_iff, hsd, basic.deref_val, hdig, basic.deref_val, hs1w]
        refine ⟨w0, hw0, by rw [← hnv, show n.val = k.val + m.val by omega]; exact hwf0, ?_,
          by rw [hdl2, ← hkv, ← hsl]; exact hsm, by rw [hdl2, ← hkv, ← hsl, ← hnv]; exact hb,
          by simp only [alloc.vec.Vec.length] at hp2; omega, fun j hj => ?_, fun sd hsd => ?_⟩
        · refine ⟨?_, by omega, by rw [hdl2, ← hkv, ← hsl], ?_, ?_⟩
          · intro x hx; rw [hdl2, ← hkv, ← hsl]; exact hall x hx
          · rw [hdl2, ← hkv, ← hsl]; omega
          · rw [← hkv, htake0, hdl2, ← hsl]; simp only [basic.deref_val]; rw [hsf, hpad]
        · obtain ⟨a, b, -⟩ := hp3 j hj
          exact ⟨a, by rw [← hs1w]; exact b⟩
        · rw [hds sd hsd]
          refine ⟨by rw [hp1], fun j hj x hx => (hp3 j hj).2.2 x hx⟩
  · apply WP.spec_bind (canonical_total data.len k (by omega))
    intro sl hsl
    have hsl' := hsl (by omega)
    step*
    exfalso
    have hb : n.val * sl.val ≤ Usize.max / 2 := by
      have hb1 : b1 = true := by assumption
      exact b1_post.1 hb1
    have e1 := Nat.mul_le_mul_right sl.val (show k.val + 1 ≤ n.val by omega)
    rw [Nat.succ_mul, Nat.mul_comm k.val] at e1
    have hk65 : k.val ≤ 65535 := by scalar_tac
    omega

end

end commonware_verification_coding.formal.encodespec
