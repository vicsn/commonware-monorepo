module

public import CommonwareCoding.Unique

/-! # Rejections

Proves `decode_rejects_other_commitments` and `decode_rejects_duplicates` of
`coding/src/reed_solomon/formal/claims.rs`, for every backend. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.rejections
open collect modelspec layout unique

/-- What decode returns when `collect` cannot succeed, on any backend whose `bytes` is `bf` and whose
`supports` is `sp`: its errors before `collect`, or the error of `collect`. -/
theorem decode_pre {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (sp : Std.Usize → Std.Usize → Bool) (hsp : ∀ k m, inst.supports env k m = ok (sp k m))
    (total min : Std.U16)
    (h0 : 0 < min.val) (h1 : min.val < total.val) (root : Digest) (chunks : Slice CS)
    (Q : core.result.Result (alloc.vec.Vec Std.U8) (rules.Error E) → Prop)
    (hunsup : ∀ k m, Q (.Err (.UnsupportedShardCount k m)))
    (hempty : chunks.val = [] → Q (.Err .NotEnoughChunks))
    (hwide : ∀ (s : Std.Usize) (h : 0 < chunks.val.length),
      s.val = (bf (chunks.val[0]'h).shard).length →
      ¬ (s.val ≤ 4294967295 ∧ total.val * s.val ≤ Usize.max / 2) → Q (.Err (.InvalidShardSize s)))
    (hcol : ∀ (s : Std.Usize) (h : 0 < chunks.val.length),
      s.val = (bf (chunks.val[0]'h).shard).length → s.val ≤ 4294967295 →
      total.val * s.val ≤ Usize.max / 2 →
      rules.collect inst env total root s chunks ⦃ r => ∃ e, r = .Err e ∧ Q (.Err e) ⦄) :
    rules.decode inst env total min root chunks ⦃ Q ⦄ := by
  unfold rules.decode
  simp only [hsp, hbf, max_data_eq, bind_tc_ok]
  step*
  · apply hempty
    have hb : b1 = true := by assumption
    rw [b1_post] at hb
    simpa [Slice.length] using hb
  · have hb : ¬ b1 = true := by assumption
    rw [b1_post] at hb
    have hne : 0 < chunks.val.length := by
      have : chunks.length ≠ 0 := hb; simp only [Slice.length] at this; omega
    have hw : ¬ (bf c.shard).len > 4294967295#usize := by assumption
    have hsv : (bf c.shard).len.val = (bf (chunks.val[0]'hne).shard).length := by
      simp [c_post, Slice.len, Slice.length]
    have hnv : n.val = total.val := by rw [n_post]; scalar_tac
    apply WP.spec_bind (codeword_fits_spec n (bf c.shard).len)
    intro b2 hb2
    split
    · rename_i hb2t
      rw [hb2t, hnv] at hb2
      have hfit := hb2.1 rfl
      apply WP.spec_bind (hcol (bf c.shard).len hne hsv (by scalar_tac) hfit)
      rintro r ⟨e, rfl, hq⟩
      simpa using hq
    · rename_i hb2f
      rw [hnv] at hb2
      simp only [WP.spec_ok]
      apply hwide _ hne hsv
      intro h; exact hb2f (hb2.2 h.2)

/-- `collect` names only an index that occurs twice, whether or not the shards are fine. -/
theorem collect_loop1_dup {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS)
    (slots : alloc.vec.Vec (Option Std.Usize)) (j : Std.Usize)
    (hj : j.val ≤ chunks.length) (hs : Slots chunks.val total.val j.val slots.val) :
    rules.collect_loop1 inst env total root shard_len chunks slots j ⦃ r =>
      ∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x) ⦄ := by
  unfold rules.collect_loop1
  simp only [hsf, hbf, bind_tc_ok]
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

theorem collect_dup {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS) :
    rules.collect inst env total root shard_len chunks ⦃ r =>
      ∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x) ⦄ := by
  unfold rules.collect
  have h0 := collect_loop0_spec total (alloc.vec.Vec.new (Option Std.Usize)) 0#usize
    (by simp) (by simp) (by simp)
  apply WP.spec_bind h0
  rintro slots ⟨hl, hn⟩
  apply collect_loop1_dup inst env sf hsf bf hbf
  · simp
  · refine ⟨hl, fun i hi => ⟨fun p h => ?_, fun _ q _ hq => by simp at hq⟩⟩
    have := hn _ (List.getElem_mem hi)
    rw [this] at h; cases h

theorem other_eq {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (root : Digest) (c : CS) :
    formal.claims.terms.other inst env root c = ok (!sf c.root root) := by
  unfold formal.claims.terms.other
  simp [hsf]

theorem foreign_loop_spec {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (root : Digest) (cs : Slice CS) (count i : Std.Usize)
    (hi : i.val ≤ cs.length) (room : count.val + (cs.length - i.val) ≤ Usize.max) :
    formal.claims.terms.foreign_loop inst env root cs count i ⦃ c =>
      c.val = count.val + ((cs.val.drop i.val).filter (fun d => !sf d.root root)).length ⦄ := by
  unfold formal.claims.terms.foreign_loop
  simp only [other_eq inst env sf hsf, bind_tc_ok]
  step*
  · have hd := List.drop_eq_getElem_cons (l := cs.val) (i := i.val) (by scalar_tac)
    subst c_post
    split
    next hx =>
      step*
      rw [hd]
      simp only [List.filter_cons, hx, ite_true, List.length_cons, c_post, count1_post, i2_post]
      omega
    next hx =>
      step*
      rw [hd]
      simp only [Bool.not_eq_true] at hx
      simp only [List.filter_cons, hx, c_post, i2_post]
      simp
  · have : cs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by cs.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem rejected_eq {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (width : Std.Usize) (c : CS) :
    formal.claims.terms.rejected inst env total root width c =
      ok (decide (¬ FineG sf bf root width.val total.val c)) := by
  unfold formal.claims.terms.rejected FineG
  simp only [hsf, hbf, bind_tc_ok]
  by_cases h1 : sf c.root root = true
  · by_cases h2 : (bf c.shard).length = width.val
    · have : ¬ ((bf c.shard).len != width) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; simpa using h2
      simp only [h1, h2, this, ite_true]
      by_cases h3 : c.index.val < total.val
      · have : ¬ c.index ≥ total := by scalar_tac
        simp [h3, this]; simpa [Slice.length] using h2
      · have : c.index ≥ total := by scalar_tac
        simp [h3, this]
    · have : ((bf c.shard).len != width) = true := by
        simp only [bne_iff_ne, ne_eq]; intro e; apply h2; simpa using congrArg UScalar.val e
      simp [h1, h2, this]
  · simp [h1]

theorem rejects_loop_spec {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (chunks : Slice CS) (width i : Std.Usize) :
    formal.claims.terms.rejects_before_slots_loop inst env total root chunks width i ⦃ b =>
      b = false → ∀ q (hq : q < chunks.val.length), i.val ≤ q →
        FineG sf bf root width.val total.val (chunks.val[q]) ⦄ := by
  unfold formal.claims.terms.rejects_before_slots_loop
  simp only [rejected_eq inst env sf hsf bf hbf]
  step*
termination_by chunks.length - i.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem rejects_spec {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (chunks : Slice CS) :
    formal.claims.terms.rejects_before_slots inst env total root chunks ⦃ b =>
      b = false → ∃ h : 0 < chunks.val.length,
        (bf (chunks.val[0]'h).shard).length ≤ 4294967295 ∧
        total.val * (bf (chunks.val[0]'h).shard).length ≤ Usize.max / 2 ∧
        ∀ c ∈ chunks.val, FineG sf bf root (bf (chunks.val[0]'h).shard).length total.val c ⦄ := by
  unfold formal.claims.terms.rejects_before_slots
  simp only [max_data_eq, hbf, bind_tc_ok]
  step*
  have hb : ¬ b = true := by assumption
  rw [b_post] at hb
  have hne : 0 < chunks.val.length := by
    have : chunks.length ≠ 0 := hb; simp only [Slice.length] at this; omega
  have hw : ¬ (bf c.shard).len > 4294967295#usize := by assumption
  have hcv : (bf c.shard).len.val = (bf (chunks.val[0]'hne).shard).length := by
    simp [c_post, Slice.len, Slice.length]
  have hnv : i1.val = total.val := by rw [i1_post]; scalar_tac
  apply WP.spec_bind (codeword_fits_spec i1 (bf c.shard).len)
  intro b2 hb2
  split
  · rename_i hb2t
    rw [hb2t, hnv, hcv] at hb2
    apply WP.spec_mono (rejects_loop_spec inst env sf hsf bf hbf total root chunks (bf c.shard).len 0#usize)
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

/-- `decode_rejects_duplicates` holds, for every backend. -/
theorem decode_rejects_duplicates_true {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (input : formal.claims.inputs.DecodeRejectsDuplicates)
    (hb : ∀ x s, ∃ v, inst.bytes x s = ok v) (hsup : ∀ x k m, ∃ v, inst.supports x k m = ok v)
    (hsm : ∀ x a b, ∃ v, inst.same x a b = ok v) :
    formal.claims.decode_rejects_duplicates inst env input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, chunks, i, j⟩
  obtain ⟨bf, hbf⟩ := pure_of_total (inst.bytes env) (hb env)
  obtain ⟨sp, hsp⟩ : ∃ sp : Std.Usize → Std.Usize → Bool, ∀ k m, inst.supports env k m = ok (sp k m) :=
    ⟨fun k m => Classical.choose (hsup env k m), fun k m => Classical.choose_spec (hsup env k m)⟩
  obtain ⟨sf, hsf⟩ : ∃ sf : Digest → Digest → Bool, ∀ a b, inst.same env a b = ok (sf a b) :=
    ⟨fun a b => Classical.choose (hsm env a b), fun a b => Classical.choose_spec (hsm env a b)⟩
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
  obtain ⟨rb, hrb, hrbp⟩ := exists_of_spec (rejects_spec inst env sf hsf bf hbf total root chunks)
  apply WP.spec_bind (decode_pre inst env bf hbf sp hsp total min hval.1 hval.2 root chunks
    (fun r => (∃ e, r = .Err e) ∧
      (∀ x, r = .Err (.DuplicateIndex x) → 2 ≤ chunks.val.countP (fun c => c.index = x)) ∧
      (∀ e, r = .Err e → (∀ x, e ≠ .DuplicateIndex x) → (∀ k m, e ≠ .UnsupportedShardCount k m) →
        rb = true)) ?_ ?_ ?_ ?_)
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
    case UnsupportedShardCount => simp
    all_goals
      simp only []
      rw [hrb]
      simp only [WP.spec_ok]
      exact ho _ rfl (by intro x h; cases h) (by intro k m h; cases h)
  · intro k m
    exact ⟨⟨_, rfl⟩, fun x h => by simp at h, fun e he _ hu => by
      injection he with he; exact absurd he.symm (hu k m)⟩
  · intro h; exfalso; rw [h] at hil; simp at hil
  · intro s h hs hn
    refine ⟨⟨_, rfl⟩, fun x h => by simp at h, fun e he _ _ => ?_⟩
    cases rb
    · exfalso
      obtain ⟨h', a, b, -⟩ := hrbp rfl
      apply hn; rw [hs]; exact ⟨a, b⟩
    · rfl
  · intro s h hs h1 h2
    obtain ⟨r1, e1, p1⟩ := exists_of_spec (collectG_spec inst env sf hsf bf hbf total root s chunks)
    obtain ⟨r2, e2, p2⟩ := exists_of_spec (collect_dup inst env sf hsf bf hbf total root s chunks)
    rw [e1] at e2
    simp only [ok.injEq] at e2
    subst e2
    rw [e1]
    simp only [WP.spec_ok]
    cases r1 with
    | Ok sl => exact absurd p1.2.1 hnd
    | Err e =>
      refine ⟨e, rfl, ⟨e, rfl⟩, fun x hx => p2 x (by injection hx with hx; rw [hx]),
        fun e' he' hnot _ => ?_⟩
      injection he' with he'
      subst he'
      cases rb
      · exfalso
        obtain ⟨h', -, -, hf⟩ := hrbp rfl
        obtain ⟨x, hx, -⟩ := p1.2 (by intro c hc; rw [hs]; exact hf c hc)
        exact hnot x hx
      · rfl

/-- `decode_rejects_other_commitments` holds, for every backend. -/
theorem decode_rejects_other_commitments_true {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (input : formal.claims.inputs.DecodeRejectsOtherCommitments)
    (hb : ∀ x s, ∃ v, inst.bytes x s = ok v) (hsup : ∀ x k m, ∃ v, inst.supports x k m = ok v)
    (hsm : ∀ x a b, ∃ v, inst.same x a b = ok v) :
    formal.claims.decode_rejects_other_commitments inst env input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, chunks⟩
  obtain ⟨bf, hbf⟩ := pure_of_total (inst.bytes env) (hb env)
  obtain ⟨sp, hsp⟩ : ∃ sp : Std.Usize → Std.Usize → Bool, ∀ k m, inst.supports env k m = ok (sp k m) :=
    ⟨fun k m => Classical.choose (hsup env k m), fun k m => Classical.choose_spec (hsup env k m)⟩
  obtain ⟨sf, hsf⟩ : ∃ sf : Digest → Digest → Bool, ∀ a b, inst.same env a b = ok (sf a b) :=
    ⟨fun a b => Classical.choose (hsm env a b), fun a b => Classical.choose_spec (hsm env a b)⟩
  apply eq_true_of_spec
  unfold formal.claims.decode_rejects_other_commitments
  dsimp only
  generalize alloc.vec.Vec.deref chunks = chunks
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true]
  have h0 := hval.1
  have h1 := hval.2
  simp only [Std.bind_ok, ite_true]
  unfold formal.claims.terms.foreign
  apply WP.spec_bind (foreign_loop_spec inst env sf hsf root chunks 0#usize 0#usize (by simp)
    (by simp only [Slice.length]; scalar_tac))
  intro F hF0'
  have hF : F.val = (chunks.val.filter (fun d => !sf d.root root)).length := by simpa using hF0'
  split
  · simp
  rename_i hF0
  have hFpos : 0 < F.val := by
    rcases Nat.eq_zero_or_pos F.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by simp [h])) hF0
    · exact h
  have hFle : F.val ≤ chunks.val.length := by
    rw [hF]; exact List.length_filter_le _ _
  obtain ⟨d, hd⟩ : ∃ d, d ∈ chunks.val.filter (fun d => !sf d.root root) :=
    List.exists_mem_of_length_pos (by omega)
  simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hd
  apply WP.spec_bind (decode_pre inst env bf hbf sp hsp total min h0 h1 root chunks
    (fun r => (∃ e, r = .Err e) ∧ ∀ e, r = .Err e → e ≠ .CommitmentMismatch →
      (∀ s, e ≠ .InvalidShardSize s) → (∀ k m, e ≠ .UnsupportedShardCount k m) →
      F.val < chunks.val.length) ?_ ?_ ?_ ?_)
  · rintro r ⟨⟨e, rfl⟩, ho⟩
    cases e
    case CommitmentMismatch => simp
    case InvalidShardSize => simp
    case UnsupportedShardCount => simp
    all_goals
      simp only [WP.spec_ok, decide_eq_true_eq]
      have := ho _ rfl (by simp) (by simp) (by simp)
      scalar_tac
  · intro k m
    exact ⟨⟨_, rfl⟩, fun e he _ _ hu => by injection he with he; exact absurd he.symm (hu k m)⟩
  · intro h; exfalso
    rw [h] at hFle; simp at hFle; omega
  · intro s h hs hn
    exact ⟨⟨_, rfl⟩, fun e he _ hs' _ => by injection he with he; exact absurd he.symm (hs' s)⟩
  · intro s h hs hw1 hw2
    by_cases hall : F.val = chunks.val.length
    · have hne : 0 < chunks.length := by simp only [Slice.length]; omega
      have hall' : ∀ x ∈ chunks.val, sf x.root root = false := by
        intro x hx
        have := (List.length_filter_eq_length_iff).1 (by rw [← hall, hF])
        simpa using this x hx
      have hr0 : sf (chunks.val[0]'hne).root root = false := hall' _ (List.getElem_mem _)
      apply WP.spec_mono (collect_mismatch inst env sf hsf total root s _ hne hr0)
      rintro r rfl
      exact ⟨_, rfl, ⟨_, rfl⟩, fun e he hm _ _ => by injection he with he; exact absurd he.symm hm⟩
    · obtain ⟨r1, e1, p1⟩ := exists_of_spec (collectG_spec inst env sf hsf bf hbf total root s chunks)
      rw [e1]
      simp only [WP.spec_ok]
      cases r1 with
      | Ok sl =>
        exfalso
        have := (p1.1 d hd.1).1
        rw [hd.2] at this
        cases this
      | Err e => exact ⟨e, rfl, ⟨e, rfl⟩, fun _ _ _ _ _ => by omega⟩

end commonware_verification_coding.formal.rejections
