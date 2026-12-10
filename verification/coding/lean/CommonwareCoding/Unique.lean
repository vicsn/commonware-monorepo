module

public import CommonwareCoding.Encode

/-! # Unique commitments and the malicious encoder

Proves `decode_commits_canonically` of `coding/src/reed_solomon/formal/claims.rs`, and the lemmas
the agreement claims share. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.unique
open collect steps modelspec layout decodespec decodemain encodespec

/-- A total method is a function. -/
theorem pure_of_total {α β : Type _} (g : α → Result β) (h : ∀ x, ∃ v, g x = ok v) :
    ∃ φ : α → β, ∀ x, g x = ok (φ x) :=
  ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

/-- A list of at most `Usize.max` digests is the contents of a slice. -/
theorem slice_of (l : List Digest) (h : l.length ≤ Usize.max) : ∃ s : Slice Digest, s.val = l :=
  ⟨Slice.from l h, by simp⟩

theorem valid_eq (total min : Std.U16) :
    formal.claims.terms.valid total min = ok (decide (0 < min.val ∧ min.val < total.val)) := by
  unfold formal.claims.terms.valid
  by_cases h : 0 < min.val
  · have : min > 0#u16 := by scalar_tac
    simp only [this, ite_true]
    by_cases h2 : min.val < total.val
    · have : total > min := by scalar_tac
      simp [this, h, h2]
    · have : ¬ total > min := by scalar_tac
      simp [this, h2]
  · have : ¬ min > 0#u16 := by scalar_tac
    simp [this, h]

/-- Two codewords of the table with the same first `k` shards are equal. -/
theorem eq_of_take {H C : Type _} (model : formal.environment.model.Model H C) (n k : Nat)
    (hmds : MDS (table model) n k) (hk : k ≤ n)
    (w w' : List Shard) (hw : w ∈ table model) (hw' : w' ∈ table model)
    (hwf : WF w n) (hwf' : WF w' n) (ht : w.take k = w'.take k) : w = w' := by
  apply hmds w hw w' hw' hwf hwf' (List.range k) List.nodup_range (by simp)
  intro p hp
  simp only [List.mem_range] at hp
  refine ⟨by omega, ?_⟩
  have a := congrArg (fun l => l[p]?) ht
  simp only [List.getElem?_take_of_lt hp] at a
  exact a

/-- Two codewords of the table that both encode `d` at width `sl` are equal. -/
theorem same_word {H C : Type _} (model : formal.environment.model.Model H C) (n k sl : Nat)
    (hmds : MDS (table model) n k) (hk : k ≤ n) (hsl : 0 < sl)
    (w w' : List Shard) (hw : w ∈ table model) (hw' : w' ∈ table model)
    (hwf : WF w n) (hwf' : WF w' n) (d : List Std.U8)
    (he : Encodes w k sl d) (he' : Encodes w' k sl d) : w = w' := by
  have ht : w.take k = w'.take k := by
    apply flat_inj _ _ sl hsl (fun x hx => he.1 x (List.mem_of_mem_take hx))
      (fun x hx => he'.1 x (List.mem_of_mem_take hx))
    rw [he.2.2.2.2, he'.2.2.2.2]
  exact eq_of_take model n k hmds hk w w' hw hw' hwf hwf' ht

theorem exists_of_spec {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all

theorem index_full (d : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) d () =
      ok (alloc.vec.Vec.deref d) := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref]
  rw [Slice.eq_iff]; simp [alloc.vec.Vec.val]

theorem eq_true_of_spec {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = ok true := by
  cases m <;> simp_all

attribute [local step] mds_spec

theorem decode_commits_canonically_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.DecodeCommitsCanonically P)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) (hp : ∀ x t i, ∃ v, ci.prove x t i = ok v)
    (hl : ∀ x p, ∃ v, ci.leaves x p = ok v) (hv : ∀ x p i d r, ∃ v, ci.verify x p i d r = ok v) :
    formal.claims.decode_commits_canonically hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, chunks⟩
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
  unfold formal.claims.decode_commits_canonically
  dsimp only
  generalize alloc.vec.Vec.deref chunks = chunks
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
  apply WP.spec_bind (check_all_spec hi ci model f hf lv hlv vf hvf total root chunks)
  intro o ho
  cases o with
  | none => simp
  | some cs =>
    obtain ⟨hcsl, hcs⟩ := ho
    have hdig : ∀ c ∈ (alloc.vec.Vec.deref cs).val, c.digest = hs f c.shard := by
      intro c hc
      simp only [basic.deref_val] at hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have := hcs j (by simp only [alloc.vec.Vec.length] at hcsl; omega) hj
      unfold checkP at this
      split_ifs at this
      all_goals (injection this with h; rw [← h])
    simp only []
    apply WP.spec_bind (decode_sound hi ci model f hf bd hbd rt hrt total min hval.1 hval.2 root
      (alloc.vec.Vec.deref cs) hdig)
    intro r hr
    cases r with
    | Err e => simp
    | Ok d =>
      obtain ⟨w, hw, hwf, sl, hsl, hfit, henc, hroot⟩ := hr d rfl
      simp only []
      apply WP.spec_bind (Pₘ := fun x => x = alloc.vec.Vec.deref d) (by rw [index_full]; simp)
      rintro _ rfl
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
        obtain ⟨c, chunks'⟩ := p
        obtain ⟨w', hw', hwf', henc', -, -, -, -, hroot'⟩ := hok c chunks' rfl
        rw [hcanon] at henc'
        have hww := same_word model total.val min.val sl hmds (by omega) hsl0 w w' hw hw' hwf hwf'
          d.val (by simpa using henc) (by simpa using henc')
        subst hww
        obtain ⟨sd, hsd⟩ := slice_of (w.map (hs f)) (by simp [hwf]; scalar_tac)
        have h1 := (hroot' sd hsd).1
        have h2 := hroot sd hsd
        show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c root ⦃ r => r = true ⦄
        rw [basic.array_eq_ok]
        simp [h1, h2]

end commonware_verification_coding.formal.unique
