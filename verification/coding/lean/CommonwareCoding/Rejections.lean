module

public import CommonwareCoding.Unique

/-! # Rejections

Proves `decode_rejects_other_commitments` and `decode_rejects_duplicates` of
`coding/src/reed_solomon/formal/claims.rs`. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.rejections
open collect modelspec layout unique

/-- What decode returns when `collect` cannot succeed: its errors before `collect`, or the error
of `collect`. -/
theorem decode_pre {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C) (total min : Std.U16)
    (h0 : 0 < min.val) (h1 : min.val < total.val) (root : Digest) (chunks : Slice CS)
    (Q : core.result.Result (alloc.vec.Vec Std.U8) (rules.Error Unit) → Prop)
    (hempty : chunks.val = [] → Q (.Err .NotEnoughChunks))
    (hwide : ∀ (s : Std.Usize) (h : 0 < chunks.val.length),
      s.val = (chunks.val[0]'h).shard.length →
      ¬ (s.val ≤ 4294967295 ∧ total.val * s.val ≤ Usize.max / 2) → Q (.Err (.InvalidShardSize s)))
    (hcol : ∀ (s : Std.Usize) (h : 0 < chunks.val.length),
      s.val = (chunks.val[0]'h).shard.length → s.val ≤ 4294967295 →
      total.val * s.val ≤ Usize.max / 2 →
      rules.collect (MB hi ci) model total root s chunks ⦃ r => ∃ e, r = .Err e ∧ Q (.Err e) ⦄) :
    rules.decode (MB hi ci) model total min root chunks ⦃ Q ⦄ := by
  unfold rules.decode
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq]
  step*
  · apply hempty
    have hb : b1 = true := by assumption
    rw [b1_post] at hb
    simpa [Slice.length] using hb
  · have hb : ¬ b1 = true := by assumption
    rw [b1_post] at hb
    have hne : 0 < chunks.val.length := by
      have : chunks.length ≠ 0 := hb; simp only [Slice.length] at this; omega
    have hw : s.len > 4294967295#usize := by assumption
    apply hwide _ hne (by simp [s_post, c_post, Slice.len, Slice.length])
    intro h; scalar_tac
  · have hb : ¬ b1 = true := by assumption
    rw [b1_post] at hb
    have hne : 0 < chunks.val.length := by
      have : chunks.length ≠ 0 := hb; simp only [Slice.length] at this; omega
    have hw : ¬ s.len > 4294967295#usize := by assumption
    have hsv : s.len.val = (chunks.val[0]'hne).shard.length := by
      simp [s_post, c_post, Slice.len, Slice.length]
    have hnv : n.val = total.val := by rw [n_post]; scalar_tac
    apply WP.spec_bind (codeword_fits_spec n s.len)
    intro b2 hb2
    split
    · rename_i hb2t
      rw [hb2t, hnv] at hb2
      have hfit := hb2.1 rfl
      apply WP.spec_bind (hcol s.len hne hsv (by scalar_tac) hfit)
      rintro r ⟨e, rfl, hq⟩
      simpa using hq
    · rename_i hb2f
      rw [hnv] at hb2
      simp only [WP.spec_ok]
      apply hwide _ hne hsv
      intro h; exact hb2f (hb2.2 h.2)

/-- `collect` names only an index that occurs twice, whether or not the shards are fine. -/
theorem collect_loop1_dup {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS)
    (slots : alloc.vec.Vec (Option Std.Usize)) (j : Std.Usize)
    (hj : j.val ≤ chunks.length) (hs : Slots chunks.val total.val j.val slots.val) :
    rules.collect_loop1 (MB hi ci) model total root shard_len chunks slots j ⦃ r =>
      ∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x) ⦄ := by
  unfold rules.collect_loop1
  step*
  · have hjl : j.val < chunks.length := by scalar_tac
    have ho : o = none := by assumption
    have hlt : ¬ chunk.index ≥ total := by assumption
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    obtain ⟨hlen, hsl⟩ := hs
    have hidx : index.val < slots.val.length := by rw [hlen, hiv]; scalar_tac
    rw [index_mut_back_post]
    refine ⟨by simp [alloc.vec.Vec.set_val_eq, hlen], ?_⟩
    intro i hi
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hi ⊢
    rw [List.getElem_set]
    by_cases hii : index.val = i
    · simp only [hii, ite_true]
      refine ⟨?_, by simp⟩
      intro p h
      have hp : p = j := by injection h with h; exact h.symm
      subst hp
      refine ⟨hjl, by omega, ?_⟩
      rw [← chunk_post, ← hii, hiv]
    · simp only [hii, ite_false]
      obtain ⟨h1, h2⟩ := hsl i hi
      refine ⟨fun p h => ?_, fun h q hq hqj => ?_⟩
      · obtain ⟨hp, hpj, hpi⟩ := h1 p h
        exact ⟨hp, by omega, hpi⟩
      · by_cases hqj' : q = j.val
        · subst hqj'
          intro e; apply hii
          rw [hiv, ← e, chunk_post]
        · exact h2 h q hq (by omega)
  · have hjl : j.val < chunks.length := by scalar_tac
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    obtain ⟨hlen, hsl⟩ := hs
    have hlt : ¬ chunk.index ≥ total := by assumption
    have hidx : index.val < slots.val.length := by rw [hlen, hiv]; scalar_tac
    obtain ⟨v, hov⟩ : ∃ v, o = some v := ⟨_, by assumption⟩
    rw [o_post] at hov
    obtain ⟨hv, hvj, hvi⟩ := (hsl index.val hidx).1 v hov
    have hc := two_le_countP chunks.val v.val j.val hvj hjl chunk.index
      (by apply UScalar.eq_of_val_eq; rw [hvi, hiv]) (by rw [chunk_post])
    intro x hx
    injection hx with hx
    injection hx with hx
    rw [← hx]; exact hc
termination_by chunks.length - j.val
decreasing_by scalar_decr_tac

theorem collect_dup {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS) :
    rules.collect (MB hi ci) model total root shard_len chunks ⦃ r =>
      ∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x) ⦄ := by
  unfold rules.collect
  have h0 := collect_loop0_spec total (alloc.vec.Vec.new (Option Std.Usize)) 0#usize
    (by simp) (by simp) (by simp)
  apply WP.spec_bind h0
  rintro slots ⟨hl, hn⟩
  apply collect_loop1_dup
  · simp
  · refine ⟨hl, fun i hi => ⟨fun p h => ?_, fun _ q _ hq => by simp at hq⟩⟩
    have := hn _ (List.getElem_mem hi)
    rw [this] at h; cases h

theorem array_ne_ok (a b : Digest) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, basic.array_eq_ok]

@[local step] theorem array_ne_spec (a b : Digest) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r = decide (a ≠ b) ⦄ := by
  rw [array_ne_ok]; simp

theorem foreign_loop_spec (root : Digest) (cs : Slice Digest) (count i : Std.Usize)
    (hi : i.val ≤ cs.length) (room : count.val + (cs.length - i.val) ≤ Usize.max) :
    formal.claims.terms.foreign_loop root cs count i ⦃ c =>
      c.val = count.val + ((cs.val.drop i.val).filter (fun d => d ≠ root)).length ⦄ := by
  unfold formal.claims.terms.foreign_loop
  step*
  · have hd := List.drop_eq_getElem_cons (l := cs.val) (i := i.val) (by scalar_tac)
    subst a_post
    split
    next hx =>
      step*
      rw [c_post, count1_post, i2_post, hd,
        List.filter_cons_of_pos (by simpa [b_post] using hx)]
      simp only [List.length_cons]; omega
    next hx =>
      step*
      rw [c_post, i2_post, hd, List.filter_cons_of_neg (by simpa [b_post] using hx)]
  · have : cs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by cs.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem rejected_eq (total : Std.U16) (root : Digest) (width : Std.Usize) (c : CS) :
    formal.claims.terms.rejected total root width c =
      ok (decide (¬ (c.root = root ∧ c.shard.length = width.val ∧ c.index.val < total.val))) := by
  unfold formal.claims.terms.rejected
  simp only [array_ne_ok]
  by_cases h1 : c.root = root
  · by_cases h2 : c.shard.length = width.val
    · have : ¬ (c.shard.len != width) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; simpa using h2
      simp only [h1, h2, ne_eq, not_true_eq_false, decide_false, this]
      by_cases h3 : c.index.val < total.val
      · have : ¬ c.index ≥ total := by scalar_tac
        simp [h3, this]
      · have : c.index ≥ total := by scalar_tac
        simp [h3, this]
    · have : (c.shard.len != width) = true := by
        simp only [bne_iff_ne, ne_eq]; intro e; apply h2; simpa using congrArg UScalar.val e
      simp [h1, h2, this]
  · simp [h1]

theorem rejects_loop_spec (total : Std.U16) (root : Digest) (chunks : Slice CS) (width i : Std.Usize) :
    formal.claims.terms.rejects_before_slots_loop total root chunks width i ⦃ b =>
      b = false → ∀ q (hq : q < chunks.val.length), i.val ≤ q →
        Fine root width.val total.val (chunks.val[q]) ⦄ := by
  unfold formal.claims.terms.rejects_before_slots_loop
  simp only [rejected_eq]
  step*
  have hc : ¬ (decide (¬ (c.root = root ∧ c.shard.length = width.val ∧
      c.index.val < total.val))) = true := by assumption
  simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
  by_cases hq : q = i.val
  · subst hq; rw [← c_post]; exact hc
  · exact b_post b_post1 q q_post (by omega)
termination_by chunks.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem rejects_spec (total : Std.U16) (root : Digest) (chunks : Slice CS) :
    formal.claims.terms.rejects_before_slots total root chunks ⦃ b =>
      b = false → ∃ h : 0 < chunks.val.length,
        (chunks.val[0]'h).shard.length ≤ 4294967295 ∧
        total.val * (chunks.val[0]'h).shard.length ≤ Usize.max / 2 ∧
        ∀ c ∈ chunks.val, Fine root (chunks.val[0]'h).shard.length total.val c ⦄ := by
  unfold formal.claims.terms.rejects_before_slots
  simp only [max_data_eq]
  step*
  have hb : ¬ b = true := by assumption
  rw [b_post] at hb
  have hne : 0 < chunks.val.length := by
    have : chunks.length ≠ 0 := hb; simp only [Slice.length] at this; omega
  have hw : ¬ c.shard.len > 4294967295#usize := by assumption
  have hcv : c.shard.len.val = (chunks.val[0]'hne).shard.length := by
    simp [c_post, alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hnv : i1.val = total.val := by rw [i1_post]; scalar_tac
  apply WP.spec_bind (codeword_fits_spec i1 c.shard.len)
  intro b2 hb2
  split
  · rename_i hb2t
    rw [hb2t, hnv, hcv] at hb2
    apply WP.spec_mono (rejects_loop_spec total root chunks c.shard.len 0#usize)
    intro r hr hrf
    refine ⟨hne, by scalar_tac, hb2.1 rfl, ?_⟩
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    rw [← hcv]
    exact hr hrf q hq (by simp)
  · simp

/-- Two places holding one index make the index list repeat. -/
theorem not_nodup_two (L : List CS) (i j : Nat) (hi : i < L.length) (hj : j < L.length)
    (hij : i ≠ j) (he : L[i].index = L[j].index) : ¬ (L.map (fun c => c.index)).Nodup := by
  intro hn
  apply hij
  have := (List.Nodup.getElem_inj_iff hn (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)).1 (by simpa using he)
  exact this

/-- `decode_rejects_duplicates` holds, for every implementation of the traits. -/
theorem decode_rejects_duplicates_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.DecodeRejectsDuplicates) :
    formal.claims.decode_rejects_duplicates hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, chunks, i, j⟩
  apply eq_true_of_spec
  unfold formal.claims.decode_rejects_duplicates
  dsimp only
  generalize alloc.vec.Vec.deref chunks = chunks
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  step*
  have hil : i.val < chunks.val.length := by
    have : ¬ i ≥ chunks.len := by assumption
    simp only [Slice.len, Slice.length] at this; scalar_tac
  have hjl : j.val < chunks.val.length := by
    have : ¬ j ≥ chunks.len := by assumption
    simp only [Slice.len, Slice.length] at this; scalar_tac
  have hij : i.val ≠ j.val := by
    have : ¬ i = j := by assumption
    intro e; exact this (UScalar.eq_of_val_eq e)
  have heq : (chunks.val[i.val]).index = (chunks.val[j.val]).index := by
    have : ¬ (c.index != c1.index) = true := by assumption
    simp only [bne_iff_ne, ne_eq, not_not] at this
    rw [← c_post, ← c1_post]; exact this
  have hnd := not_nodup_two chunks.val i.val j.val hil hjl hij heq
  obtain ⟨rb, hrb, hrbp⟩ := exists_of_spec (rejects_spec total root chunks)
  apply WP.spec_bind (decode_pre hi ci model total min hval.1 hval.2 root chunks
    (fun r => (∃ e, r = .Err e) ∧
      (∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x)) ∧
      (∀ e, r = .Err e → (∀ x, e ≠ .DuplicateIndex x) → rb = true)) ?_ ?_ ?_)
  · rintro r ⟨⟨e, rfl⟩, hd, ho⟩
    cases e
    case DuplicateIndex x =>
      simp only []
      apply WP.spec_bind (count_index_spec chunks x)
      intro c hc
      have := hd x rfl
      rw [List.countP_eq_length_filter] at this
      simp only [WP.spec_ok]
      simp only [decide_eq_true_eq]
      scalar_tac
    all_goals
      simp only []
      rw [hrb]
      simp only [WP.spec_ok]
      exact ho _ rfl (by intro x h; cases h)
  · intro h; exfalso; rw [h] at hil; simp at hil
  · intro s h hs hn
    refine ⟨⟨_, rfl⟩, fun x h => by simp at h, fun e he _ => ?_⟩
    cases rb
    · exfalso
      obtain ⟨h', a, b, -⟩ := hrbp rfl
      apply hn; rw [hs]; exact ⟨a, b⟩
    · rfl
  · intro s h hs h1 h2
    obtain ⟨r1, e1, p1⟩ := exists_of_spec (collect_spec hi ci model total root s chunks)
    obtain ⟨r2, e2, p2⟩ := exists_of_spec (collect_dup hi ci model total root s chunks)
    rw [e1] at e2
    simp only [ok.injEq] at e2
    subst e2
    rw [e1]
    simp only [WP.spec_ok]
    cases r1 with
    | Ok sl => exact absurd p1.2.1 hnd
    | Err e =>
      refine ⟨e, rfl, ⟨e, rfl⟩, fun x hx => p2 x (by injection hx with hx; rw [hx]), fun e' he' hnot => ?_⟩
      injection he' with he'
      subst he'
      cases rb
      · exfalso
        obtain ⟨h', -, -, hf⟩ := hrbp rfl
        obtain ⟨x, hx, -⟩ := p1.2 (by intro c hc; rw [hs]; exact hf c hc)
        exact hnot x hx
      · rfl

theorem checkP_root {P : Type _} (f : Slice Std.U8 → Digest) (lv : P → Std.U32)
    (vf : P → Std.U32 → Digest → Digest → Bool) (total : Std.U16) (commitment : Digest)
    (index : Std.U16) (shard : Shard) (sidx : Std.U16) (proof : P) (c : CS)
    (h : checkP f lv vf total commitment index shard sidx proof = .Ok c) : c.root = commitment := by
  unfold checkP at h
  split_ifs at h
  all_goals first
    | (injection h with h; rw [← h])
    | (exfalso; injection h)

theorem check_against_spec_loop {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
    (lv : P → Std.U32) (hlv : ∀ p, ci.leaves model.commitment p = ok (lv p))
    (vf : P → Std.U32 → Digest → Digest → Bool)
    (hvf : ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r))
    (total : Std.U16) (commitments : Slice Digest) (chunks : Slice (rules.Chunk Shard P))
    (checked : alloc.vec.Vec CS) (i : Std.Usize)
    (hlen : commitments.val.length = chunks.val.length) (hil : i.val ≤ chunks.val.length)
    (hc : checked.val.length = i.val)
    (hr : ∀ p (h1 : p < checked.val.length) (h2 : p < commitments.val.length),
      (checked.val[p]).root = commitments.val[p]) :
    formal.environment.harness.check_against_loop hi ci model total commitments chunks checked i ⦃ o =>
      match o with
      | none => True
      | some cs => cs.val.length = commitments.val.length ∧
          ∀ p (h1 : p < cs.val.length) (h2 : p < commitments.val.length),
            (cs.val[p]).root = commitments.val[p] ⦄ := by
  unfold formal.environment.harness.check_against_loop
  simp only [check_eq hi ci model f hf lv hlv vf hvf]
  step*
  · simp [checked1_post, hc, i3_post]
  · have hcr : c.root = a := checkP_root f lv vf total a _ _ _ _ c (by assumption)
    intro p hp1 hp2
    simp only [checked1_post, List.length_append, List.length_singleton] at hp1
    simp only [checked1_post]
    by_cases hpi : p < checked.val.length
    · rw [List.getElem_append_left hpi]; exact hr p hpi hp2
    · have : p = checked.val.length := by omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hcr, a_post]; simp [hc]
termination_by chunks.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

/-- `decode_rejects_other_commitments` holds. -/
theorem decode_rejects_other_commitments_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.DecodeRejectsOtherCommitments P)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hl : ∀ x p, ∃ v, ci.leaves x p = ok v)
    (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.decode_rejects_other_commitments hi ci model input =
      ok true := by
  rcases input with ⟨⟨total, min⟩, root, commitments, chunks⟩
  obtain ⟨f, hf⟩ := basic.hash_total hi model.hasher (hh _)
  obtain ⟨lv, hlv⟩ := pure_of_total (ci.leaves model.commitment) (hl _)
  obtain ⟨vf, hvf⟩ : ∃ vf : P → Std.U32 → Digest → Digest → Bool,
      ∀ p i d r, ci.verify model.commitment p i d r = ok (vf p i d r) :=
    ⟨fun p i d r => Classical.choose (hv _ p i d r), fun p i d r => Classical.choose_spec (hv _ p i d r)⟩
  apply eq_true_of_spec
  unfold formal.claims.decode_rejects_other_commitments
  dsimp only
  generalize alloc.vec.Vec.deref commitments = commitments
  generalize alloc.vec.Vec.deref chunks = chunks
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  step*
  have hne : ¬ (commitments.len != chunks.len) = true := by assumption
  have hlen : commitments.val.length = chunks.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    have := congrArg UScalar.val hne
    simpa [Slice.len, Slice.length] using this
  apply WP.spec_bind (check_against_spec_loop hi ci model f hf lv hlv vf hvf total commitments chunks
    (alloc.vec.Vec.new CS) 0#usize hlen (by simp) (by simp) (by simp))
  intro o ho
  cases o with
  | none => simp
  | some checked =>
  obtain ⟨hL, hr⟩ := ho
  have h0 := hval.1
  have h1 := hval.2
  simp only []
  unfold formal.claims.terms.foreign
  apply WP.spec_bind (foreign_loop_spec root commitments 0#usize 0#usize (by simp)
    (by simp only [Slice.length]; scalar_tac))
  intro F hF0'
  have hF : F.val = (commitments.val.filter (fun d => d ≠ root)).length := by simpa using hF0'
  split
  · simp
  rename_i hF0
  have hFpos : 0 < F.val := by
    rcases Nat.eq_zero_or_pos F.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by simp [h])) hF0
    · exact h
  have hFle : F.val ≤ commitments.val.length := by
    rw [hF]; exact List.length_filter_le _ _
  obtain ⟨d, hd⟩ : ∃ d, d ∈ commitments.val.filter (fun d => d ≠ root) :=
    List.exists_mem_of_length_pos (by omega)
  simp only [List.mem_filter, decide_eq_true_eq] at hd
  obtain ⟨⟨p, hp, hpd⟩, hdr⟩ := hd.1 |> List.getElem_of_mem |> fun h => (⟨h, hd.2⟩ : _ ∧ _)
  have hcl : checked.len.val = checked.val.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  apply WP.spec_bind (decode_pre hi ci model total min h0 h1 root (alloc.vec.Vec.deref checked)
    (fun r => (∃ e, r = .Err e) ∧ ∀ e, r = .Err e → e ≠ .CommitmentMismatch →
      (∀ s, e ≠ .InvalidShardSize s) → F.val < checked.val.length) ?_ ?_ ?_)
  · rintro r ⟨⟨e, rfl⟩, ho⟩
    cases e
    case CommitmentMismatch => simp
    case InvalidShardSize => simp
    all_goals
      simp only [WP.spec_ok, decide_eq_true_eq]
      have := ho _ rfl (by simp) (by simp)
      scalar_tac
  · intro h; exfalso
    simp only [basic.deref_val] at h
    have := congrArg List.length h
    simp only [List.length_nil] at this; omega
  · intro s h hs hn
    exact ⟨⟨_, rfl⟩, fun e he _ hs' => by injection he with he; exact absurd he.symm (hs' s)⟩
  · intro s h hs hw1 hw2
    by_cases hall : F.val = commitments.val.length
    · have hne : 0 < (alloc.vec.Vec.deref checked).length := by
        simp only [Slice.length, basic.deref_val]; omega
      have hall' : ∀ x ∈ commitments.val, x ≠ root := by
        intro x hx
        have := (List.length_filter_eq_length_iff).1 (by rw [← hall, hF])
        simpa using this x hx
      have hr0 : ((alloc.vec.Vec.deref checked).val[0]'hne).root ≠ root := by
        simp only [basic.deref_val]
        rw [hr 0 (by omega) (by omega)]
        exact hall' _ (List.getElem_mem _)
      apply WP.spec_mono (collect_mismatch hi ci model total root s _ hne hr0)
      rintro r rfl
      exact ⟨_, rfl, ⟨_, rfl⟩, fun e he hm _ => by injection he with he; exact absurd he.symm hm⟩
    · obtain ⟨r1, e1, p1⟩ := exists_of_spec (collect_spec hi ci model total root s
        (alloc.vec.Vec.deref checked))
      rw [e1]
      simp only [WP.spec_ok]
      cases r1 with
      | Ok sl =>
        exfalso
        have hpc : p < checked.val.length := by omega
        have := (p1.1 _ (by simp only [basic.deref_val]; exact List.getElem_mem hpc)).1
        rw [hr p hpc hp, hpd] at this
        exact hdr this
      | Err e => exact ⟨e, rfl, ⟨e, rfl⟩, fun _ _ _ _ => by omega⟩

end commonware_verification_coding.formal.rejections
