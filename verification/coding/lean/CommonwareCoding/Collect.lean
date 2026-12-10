module

public import CommonwareCoding.Basic

/-! # Indexing checked shards by position

What `collect` of `rules.rs` returns on any backend, and on the model. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.collect

abbrev CS := rules.Checked Digest Shard

/-- A checked shard decode accepts before indexing: checked against `root`, `w` bytes wide, and
with an index below `total`. -/
def Fine (root : Digest) (w total : Nat) (c : CS) : Prop :=
  c.root = root ∧ c.shard.length = w ∧ c.index.val < total

/-- `Fine` on any backend, whose `same` is `sf` and whose `bytes` is `bf`. -/
def FineG (sf : Digest → Digest → Bool) (bf : Shard → Slice Std.U8) (root : Digest) (w total : Nat)
    (c : CS) : Prop :=
  sf c.root root = true ∧ (bf c.shard).length = w ∧ c.index.val < total

instance (sf : Digest → Digest → Bool) (bf : Shard → Slice Std.U8) (root : Digest) (w total : Nat)
    (c : CS) : Decidable (FineG sf bf root w total c) := by
  unfold FineG; infer_instance

theorem fineG_model (root : Digest) (w total : Nat) (c : CS) :
    FineG (fun a b => decide (a = b)) alloc.vec.Vec.deref root w total c ↔ Fine root w total c := by
  simp [FineG, Fine]

/-- `slots` maps each position below `total` to the place in `L` of the shard with that index, among
the first `j`. -/
def Slots (L : List CS) (total j : Nat) (slots : List (Option Std.Usize)) : Prop :=
  slots.length = total ∧ ∀ i (hi : i < slots.length),
    (∀ p : Std.Usize, slots[i] = some p →
      ∃ (hp : p.val < L.length), p.val < j ∧ (L[p.val]).index.val = i) ∧
    (slots[i] = none → ∀ q (hq : q < L.length), q < j → (L[q]).index.val ≠ i)

theorem collect_loop0_spec (total : Std.U16) (slots : alloc.vec.Vec (Option Std.Usize))
    (i : Std.Usize) (hi : i.val ≤ total.val) (hs : slots.length = i.val)
    (hn : ∀ x ∈ slots.val, x = none) :
    rules.collect_loop0 total slots i ⦃ r => r.length = total.val ∧ ∀ x ∈ r.val, x = none ⦄ := by
  unfold rules.collect_loop0
  step*
  · simp [alloc.vec.Vec.length, slots1_post, i2_post]
    simp [alloc.vec.Vec.length] at hs
    omega
  · intro x hx
    rw [slots1_post] at hx
    simp at hx
    rcases hx with hx | hx
    · exact hn x hx
    · exact hx
termination_by total.val - i.val
decreasing_by scalar_decr_tac

theorem err_bad {Fn : CS → Prop} (L : List CS) (c : CS) (hc : c ∈ L)
    (hb : ¬ Fn c) (Q : Prop) :
    ¬ ((∀ c ∈ L, Fn c) ∧ (L.map (fun c => c.index)).Nodup) ∧
      ((∀ c ∈ L, Fn c) → Q) :=
  ⟨fun h => hb (h.1 c hc), fun h => absurd (h c hc) hb⟩

/-- Two places below and from `j` holding one index make it appear twice. -/
theorem two_le_countP (L : List CS) (v j : Nat) (hv : v < j) (hj : j < L.length) (x : Std.U16)
    (h1 : (L[v]'(by omega)).index = x) (h2 : L[j].index = x) :
    2 ≤ L.countP (fun c => c.index = x) := by
  rw [← List.take_append_drop j L, List.countP_append]
  have a : 0 < (L.take j).countP (fun c => c.index = x) := by
    rw [List.countP_pos_iff]
    exact ⟨L[v]'(by omega), by
      rw [← List.getElem_take (j := j) (h := by simp; omega)]; apply List.getElem_mem, by simp [h1]⟩
  have b : 0 < (L.drop j).countP (fun c => c.index = x) := by
    rw [List.countP_pos_iff]
    exact ⟨L[j], by
      rw [show L[j] = (L.drop j)[0]'(by simp; omega) by simp]; apply List.getElem_mem, by simp [h2]⟩
  omega

theorem not_nodup_of_countP (L : List CS) (x : Std.U16) (h : 2 ≤ L.countP (fun c => c.index = x)) :
    ¬ (L.map (fun c => c.index)).Nodup := by
  intro hn
  have := List.nodup_iff_count_le_one.1 hn x
  simp only [List.count_eq_countP, List.countP_map] at this
  have e : List.countP ((fun y => y == x) ∘ fun c => c.index) L =
      List.countP (fun c => decide (c.index = x)) L := by
    congr 1; funext c
    simp only [Function.comp]
    by_cases hc : c.index = x <;> simp [hc]
  omega

theorem collect_loop1_spec {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS)
    (slots : alloc.vec.Vec (Option Std.Usize)) (j : Std.Usize)
    (hj : j.val ≤ chunks.length) (hs : Slots chunks.val total.val j.val slots.val)
    (hpre : ∀ p (h : p < chunks.length), p < j.val → FineG sf bf root shard_len.val total.val chunks.val[p])
    (hnd : ((chunks.val.take j.val).map (fun c => c.index)).Nodup) :
    rules.collect_loop1 inst env total root shard_len chunks slots j ⦃ r => match r with
      | .Ok s => (∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) ∧
          (chunks.val.map (fun c => c.index)).Nodup ∧ Slots chunks.val total.val chunks.length s.val
      | .Err e => ¬ ((∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) ∧
            (chunks.val.map (fun c => c.index)).Nodup) ∧
          ((∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) →
            ∃ x, e = .DuplicateIndex x ∧ 2 ≤ chunks.val.countP (fun c => c.index = x)) ⦄ := by
  unfold rules.collect_loop1
  simp only [hsf, hbf, bind_tc_ok]
  step*
  · have hjl : j.val < chunks.length := by scalar_tac
    refine err_bad _ chunk (by rw [chunk_post]; apply List.getElem_mem) ?_ _
    intro hf
    have hw : ((bf chunk.shard).len != shard_len) = true := by assumption
    simp only [bne_iff_ne, ne_eq] at hw
    apply hw
    apply UScalar.eq_of_val_eq
    simp [hf.2.1]
  · have hjl : j.val < chunks.length := by scalar_tac
    refine err_bad _ chunk (by rw [chunk_post]; apply List.getElem_mem) ?_ _
    intro hf
    have hw : chunk.index ≥ total := by assumption
    have := hf.2.2
    scalar_tac
  · -- the slots after taking position j
    have hjl : j.val < chunks.length := by scalar_tac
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
  · -- every shard up to j is fine
    have hjl : j.val < chunks.length := by scalar_tac
    have hb : sf chunk.root root = true := by assumption
    have hw : ¬ ((bf chunk.shard).len != shard_len) = true := by assumption
    have hlt : ¬ chunk.index ≥ total := by assumption
    intro p hp hpj
    by_cases hpj' : p < j.val
    · exact hpre p hp hpj'
    · have : p = j.val := by omega
      subst this
      rw [← chunk_post]
      refine ⟨hb, ?_, by scalar_tac⟩
      simp only [bne_iff_ne, ne_eq, not_not] at hw
      have := congrArg UScalar.val hw
      simpa using this
  · -- indices up to j are distinct
    have hjl : j.val < chunks.length := by scalar_tac
    have ho : o = none := by assumption
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    obtain ⟨hlen, hsl⟩ := hs
    have hidx : index.val < slots.val.length := by
      have hlt : ¬ chunk.index ≥ total := by assumption
      rw [hlen, hiv]; scalar_tac
    rw [j1_post, List.take_add_one, List.getElem?_eq_getElem hjl]
    simp only [Option.toList_some]
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, hr, hrq⟩ := List.getElem_of_mem hq
    have hrj : r < j.val := by simp at hr; omega
    have hrl : r < chunks.val.length := by simp at hr; omega
    have hq' : q = chunks.val[r] := by rw [← hrq, List.getElem_take]
    rw [o_post] at ho
    apply (hsl index.val hidx).2 ho r hrl hrj
    rw [hiv, ← hq', hxy, chunk_post]
  · -- a repeated index
    have hjl : j.val < chunks.length := by scalar_tac
    have hiv : index.val = chunk.index.val := by rw [index_post]; scalar_tac
    obtain ⟨hlen, hsl⟩ := hs
    have hlt : ¬ chunk.index ≥ total := by assumption
    have hidx : index.val < slots.val.length := by rw [hlen, hiv]; scalar_tac
    obtain ⟨v, hov⟩ : ∃ v, o = some v := ⟨_, by assumption⟩
    rw [o_post] at hov
    obtain ⟨hv, hvj, hvi⟩ := (hsl index.val hidx).1 v hov
    have hc := two_le_countP chunks.val v.val j.val hvj hjl chunk.index
      (by apply UScalar.eq_of_val_eq; rw [hvi, hiv]) (by rw [chunk_post])
    exact ⟨fun h => not_nodup_of_countP _ _ hc h.2, fun _ => ⟨chunk.index, rfl, hc⟩⟩
  · have hjl : j.val < chunks.length := by scalar_tac
    have hb : ¬ sf chunk.root root = true := by assumption
    refine err_bad _ chunk (by rw [chunk_post]; apply List.getElem_mem) ?_ _
    intro hf
    exact hb hf.1
  · have hjl : chunks.length ≤ j.val := by scalar_tac
    have hjeq : j.val = chunks.length := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hc
      exact hpre p hp (by simp only [Slice.length] at hjeq; omega)
    · rw [hjeq, List.take_length] at hnd
      exact hnd
    · rw [← hjeq]; exact hs
termination_by chunks.length - j.val
decreasing_by scalar_decr_tac

theorem collectG_spec {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (bf : Shard → Slice Std.U8) (hbf : ∀ s, inst.bytes env s = ok (bf s))
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS) :
    rules.collect inst env total root shard_len chunks ⦃ r => match r with
      | .Ok s => (∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) ∧
          (chunks.val.map (fun c => c.index)).Nodup ∧ Slots chunks.val total.val chunks.length s.val
      | .Err e => ¬ ((∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) ∧
            (chunks.val.map (fun c => c.index)).Nodup) ∧
          ((∀ c ∈ chunks.val, FineG sf bf root shard_len.val total.val c) →
            ∃ x, e = .DuplicateIndex x ∧ 2 ≤ chunks.val.countP (fun c => c.index = x)) ⦄ := by
  unfold rules.collect
  have h0 := collect_loop0_spec total (alloc.vec.Vec.new (Option Std.Usize)) 0#usize
    (by simp) (by simp) (by simp)
  apply WP.spec_bind h0
  rintro slots ⟨hl, hn⟩
  apply collect_loop1_spec inst env sf hsf bf hbf
  · simp
  · refine ⟨hl, fun i hi => ⟨fun p h => ?_, fun _ q _ hq => by simp at hq⟩⟩
    have := hn _ (List.getElem_mem hi)
    rw [this] at h; cases h
  · intro p _ hp; simp at hp
  · simp

theorem model_same {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (a b : Digest) : (MB hi ci).same model a b = ok (decide (a = b)) :=
  basic.same_ok hi ci model a b

theorem model_bytes {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (s : Shard) : (MB hi ci).bytes model s = ok (alloc.vec.Vec.deref s) := by
  simp [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.bytes]

theorem collect_spec {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P) (model : formal.environment.model.Model H C)
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS) :
    rules.collect (MB hi ci) model total root shard_len chunks ⦃ r => match r with
      | .Ok s => (∀ c ∈ chunks.val, Fine root shard_len.val total.val c) ∧
          (chunks.val.map (fun c => c.index)).Nodup ∧ Slots chunks.val total.val chunks.length s.val
      | .Err e => ¬ ((∀ c ∈ chunks.val, Fine root shard_len.val total.val c) ∧
            (chunks.val.map (fun c => c.index)).Nodup) ∧
          ((∀ c ∈ chunks.val, Fine root shard_len.val total.val c) →
            ∃ x, e = .DuplicateIndex x ∧ 2 ≤ chunks.val.countP (fun c => c.index = x)) ⦄ := by
  have h := collectG_spec (MB hi ci) model _ (model_same hi ci model) _ (model_bytes hi ci model)
    total root shard_len chunks
  apply WP.spec_mono h
  intro r hr
  cases r <;> simpa only [fineG_model] using hr

theorem collect_mismatch {B T P E : Type _} (inst : rules.Backend B Shard Digest T P E) (env : B)
    (sf : Digest → Digest → Bool) (hsf : ∀ a b, inst.same env a b = ok (sf a b))
    (total : Std.U16) (root : Digest) (shard_len : Std.Usize) (chunks : Slice CS)
    (hne : 0 < chunks.length) (hr : sf (chunks.val[0]'hne).root root = false) :
    rules.collect inst env total root shard_len chunks ⦃ r =>
      r = .Err .CommitmentMismatch ⦄ := by
  unfold rules.collect
  have h0 := collect_loop0_spec total (alloc.vec.Vec.new (Option Std.Usize)) 0#usize
    (by simp) (by simp) (by simp)
  apply WP.spec_bind h0
  rintro slots -
  unfold rules.collect_loop1
  simp only [hsf, bind_tc_ok]
  step*


end commonware_verification_coding.formal.collect
