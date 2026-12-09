module

public import CommonwareCoding.Steps
public import CommonwareCoding.ModelSpec
public import CommonwareCoding.Layout

/-! # What decode returns

The commitment check, re-encoding and reconstruction of `rules.rs` on the model, and from them
what a successful decode establishes and when decode succeeds. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.decodespec
open collect steps modelspec layout

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

/-- The digest of a shard. -/
abbrev hs (f : Slice Std.U8 → Digest) (x : Shard) : Digest := f (alloc.vec.Vec.deref x)

include hf hbd hrt in
theorem verify_commitment_spec (root : Digest) (word : Slice Shard) (known : Slice (Option Digest))
    (hl : known.length = word.length) :
    rules.verify_commitment (MB hi ci) model root word known ⦃ r =>
      (r = .Ok () ∨ r = .Err .Inconsistent) ∧
      ∀ s : Slice Digest, s.val = fill (hs f) word.val known.val →
        (r = .Ok () ↔ rt (bd s) = root) ⦄ := by
  unfold rules.verify_commitment
  have h0 := verify_loop0_spec hi ci word known (alloc.vec.Vec.new _) 0#usize (le_of_eq hl) (by simp)
    (by simp [missingL])
  apply WP.spec_bind h0
  intro missing hmiss
  have h1 := hash_many_spec hi ci model f hf (alloc.vec.Vec.deref missing)
  apply WP.spec_bind h1
  intro hashed hhashed
  have hlen : hashed.len = missing.len := by
    apply UScalar.eq_of_val_eq
    have := congrArg List.length hhashed
    simp at this
    simp [alloc.vec.Vec.len, this]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
  have h2 := verify_loop1_spec known hashed (alloc.vec.Vec.new _) 0#usize 0#usize word.val (hs f)
    (le_of_eq hl) (by simp) (by rw [hhashed, ← hmiss]; simp [hs]) (by simp [fill]) (by simp)
  apply WP.spec_bind h2
  intro digests hdig
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.build,
    formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.root,
    hbd, hrt, bind_tc_ok]
  have hs_eq : ∀ s : Slice Digest, s.val = fill (hs f) word.val known.val →
      s = alloc.vec.Vec.deref digests := by
    intro s hs; rw [Slice.eq_iff]; simp [hs, hdig]
  step*

/-- `w` holds, at each of its first `n` positions, the shard the slots provide there. -/
def Agree (L : List CS) (slots : List (Option Std.Usize)) (n : Nat) (w : List Shard) : Prop :=
  ∀ i < n, ∀ c, sv L slots i = some c → w[i]? = some c.shard

/-- Every digest in `known` is the one a checked shard at that position of `w` carries. -/
def KnownOK (L : List CS) (slots : List (Option Std.Usize)) (n : Nat) (w : List Shard)
    (known : List (Option Digest)) : Prop :=
  known.length = n ∧ ∀ i < n, ∀ d, known[i]? = some (some d) →
    ∃ c, sv L slots i = some c ∧ c.digest = d ∧ w[i]? = some c.shard

theorem prov_full (L : List CS) (slots : List (Option Std.Usize)) :
    ∀ k, (prov L slots k).length = k →
      ∀ i < k, ∃ c, sv L slots i = some c ∧ (prov L slots k)[i]? = some (i, c.shard)
  | 0, _, i, hi => by omega
  | k + 1, h, i, hi => by
    rw [prov_succ] at h ⊢
    have hle := prov_length L slots k
    cases hsv : sv L slots k with
    | none => simp [hsv] at h; omega
    | some c =>
      simp only [hsv, Option.map_some, Option.toList_some, List.length_append,
        List.length_singleton] at h ⊢
      have hk : (prov L slots k).length = k := by omega
      by_cases hik : i < k
      · obtain ⟨c', h1, h2⟩ := prov_full L slots k hk i hik
        exact ⟨c', h1, by rw [List.getElem?_append_left (by omega), h2]⟩
      · have : i = k := by omega
        subst this
        exact ⟨c, hsv, by rw [List.getElem?_append_right (by omega)]; simp [hk]⟩

theorem reencode_spec (k m : Std.Usize) (chunks : Slice CS) (slots : Slice (Option Std.Usize))
    (provided : Slice (Std.Usize × Shard)) (hkm : k.val + m.val ≤ slots.length)
    (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hpl : provided.length = k.val)
    (hprov : provided.val.map (fun q => (q.1.val, q.2)) = prov chunks.val slots.val k.val) :
    rules.reencode (MB hi ci) model k m chunks slots provided ⦃ r =>
      (∀ p, r = .Ok p → ∃ w ∈ table model, WF w (k.val + m.val) ∧ p.1.val = w ∧
        Agree chunks.val slots.val (k.val + m.val) w ∧
        KnownOK chunks.val slots.val (k.val + m.val) w p.2.val) ∧
      (MDS (table model) (k.val + m.val) k.val → ∀ w ∈ table model, WF w (k.val + m.val) →
        Agree chunks.val slots.val (k.val + m.val) w → ∃ p, r = .Ok p ∧ p.1.val = w) ⦄ := by
  -- every original is provided, in order
  have hfull := prov_full chunks.val slots.val k.val (by rw [← hprov]; simp [hpl])
  have horig : ∀ i < k.val, ∃ c, sv chunks.val slots.val i = some c ∧
      (provided.val.map (fun q => q.2))[i]? = some c.shard := by
    intro i hi
    obtain ⟨c, h1, h2⟩ := hfull i hi
    refine ⟨c, h1, ?_⟩
    rw [← hprov, List.getElem?_map] at h2
    rw [List.getElem?_map]
    cases hq : provided.val[i]? with
    | none => simp [hq] at h2
    | some q => simp [hq] at h2 ⊢; exact h2.2
  unfold rules.reencode
  have h0 := reencode_loop0_spec hi ci k provided (alloc.vec.Vec.new _) 0#usize (by simp [hpl])
    (by simp) (by simp)
  apply WP.spec_bind h0
  intro word hword
  rw [List.take_of_length_le (by simp [hpl])] at hword
  have he := encode_spec hi ci model k m (alloc.vec.Vec.deref word) (by scalar_tac)
  apply WP.spec_bind he
  intro r hr
  have hwl : (alloc.vec.Vec.deref word).length = k.val := by simp [hword, hpl]
  have hwl' : word.val.length = k.val := by simp [hword, hpl]
  -- the originals agree with any codeword that agrees with the slots
  have horig_agree : ∀ w : List Shard, w.length = k.val + m.val →
      Agree chunks.val slots.val (k.val + m.val) w → w.take k.val = (alloc.vec.Vec.deref word).val := by
    intro w hwlen hag
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k.val
    · obtain ⟨c, h1, h2⟩ := horig i hi
      rw [List.getElem?_take_of_lt hi, hag i (by omega) c h1]
      simp only [basic.deref_val, hword]; rw [h2]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hword, hpl]; omega)]
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨fun p hp => (nomatch hp), fun hmds w hw hwf hag => ?_⟩
    exfalso
    rcases hr with hr | hr
    · exact hr hwl
    · exact hr w hw hwf (horig_agree w hwf.1 hag)
  | Ok rec =>
    obtain ⟨w0, hw0, hwf0, htake0, hrec0⟩ := hr
    simp only []
    have hrl : rec.len = m := by
      apply UScalar.eq_of_val_eq
      have := congrArg List.length hrec0
      simp [hwf0.1] at this
      simp [alloc.vec.Vec.len, this]
    simp only [hrl, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have h1 := reencode_loop1_spec hi ci model k m chunks slots word rec 0#usize hkm hn hok
      (by simp [alloc.vec.Vec.length, hrec0, hwf0.1]) (by simp) (alloc.vec.Vec.deref word).val
      (by simpa using hwl) (by simp) (by intro t ht; simp at ht)
    apply WP.spec_mono h1
    intro r1 hr1
    have hw0eq : (alloc.vec.Vec.deref word).val ++ rec.val = w0 := by
      rw [← htake0, hrec0, List.take_append_drop]
    -- a codeword that agrees with the slots is w0
    have huniq : MDS (table model) (k.val + m.val) k.val → ∀ w ∈ table model,
        WF w (k.val + m.val) → Agree chunks.val slots.val (k.val + m.val) w → w = w0 := by
      intro hmds w hw hwf hag
      apply hmds w hw w0 hw0 hwf hwf0 (List.range k.val) (List.nodup_range) (by simp)
      intro p hp
      simp only [List.mem_range] at hp
      refine ⟨by omega, ?_⟩
      have a := congrArg (fun l => l[p]?) (horig_agree w hwf.1 hag)
      have b := congrArg (fun l => l[p]?) htake0
      simp only [List.getElem?_take_of_lt hp] at a b
      rw [a, b]
    cases r1 with
    | Err e =>
      obtain ⟨-, t, ht, c, hc, hne⟩ := hr1
      refine ⟨fun p hp => (nomatch hp), fun hmds w hw hwf hag => ?_⟩
      exfalso
      have := huniq hmds w hw hwf hag
      subst this
      apply hne
      have := hag (k.val + t) (by omega) c hc
      rw [← hw0eq, List.getElem?_append_right (by simp [hwl'])] at this
      simpa [hwl'] using this
    | Ok p =>
      obtain ⟨hp1, hcmp, hp2⟩ := hr1
      have hag0 : Agree chunks.val slots.val (k.val + m.val) w0 := by
        intro i hi c hc
        rw [← hw0eq]
        by_cases hik : i < k.val
        · rw [List.getElem?_append_left (by simp [hwl']; exact hik)]
          obtain ⟨c', h1, h2⟩ := horig i hik
          rw [hc] at h1; injection h1 with h1; subst h1
          simp only [basic.deref_val, hword]; exact h2
        · rw [List.getElem?_append_right (by simp [hwl']; omega)]
          have := hcmp (i - k.val) (by omega) c (by rw [show k.val + (i - k.val) = i by omega]; exact hc)
          simpa [hwl'] using this
      refine ⟨fun p' hp' => ?_, fun hmds w hw hwf hag => ⟨p, rfl, ?_⟩⟩
      · cases hp'
        refine ⟨w0, hw0, hwf0, by rw [hp1, hw0eq], hag0, ?_, ?_⟩
        · rw [hp2]; simp [knownL]
        · intro i hi d hd
          rw [hp2] at hd
          simp only [knownL, List.getElem?_map, List.getElem?_range hi, Option.map_some] at hd
          cases hsv : sv chunks.val slots.val i with
          | none => simp [hsv] at hd
          | some c =>
            simp [hsv] at hd
            exact ⟨c, rfl, hd, hag0 i hi c hsv⟩
      · rw [hp1, hw0eq, huniq hmds w hw hwf hag]

theorem mem_prov (L : List CS) (slots : List (Option Std.Usize)) (k : Nat) (q : Nat × Shard) :
    q ∈ prov L slots k ↔ q.1 < k ∧ ∃ c, sv L slots q.1 = some c ∧ q.2 = c.shard := by
  simp only [prov, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, c, hc, rfl⟩; exact ⟨hi, c, hc, rfl⟩
  · rintro ⟨hi, c, hc, he⟩; exact ⟨q.1, hi, c, hc, by rw [← he]⟩

theorem mem_presR (L : List CS) (slots : List (Option Std.Usize)) (k j : Nat) (q : Nat × Shard) :
    q ∈ presR L slots k j ↔ q.1 < j ∧ ∃ c, sv L slots (k + q.1) = some c ∧ q.2 = c.shard := by
  simp only [presR, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, c, hc, rfl⟩; exact ⟨hi, c, hc, rfl⟩
  · rintro ⟨hi, c, hc, he⟩; exact ⟨q.1, hi, c, hc, by rw [← he]⟩

theorem prov_fst_nodup (L : List CS) (slots : List (Option Std.Usize)) (k : Nat) :
    ((prov L slots k).map Prod.fst).Nodup := by
  simp only [prov, List.map_filterMap]
  apply List.Nodup.filterMap _ List.nodup_range
  intro a a' b ha ha'
  simp only [Option.map_map, Option.mem_def, Option.map_eq_some_iff] at ha ha'
  obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := ha'; simpa using h.symm

theorem presR_fst_nodup (L : List CS) (slots : List (Option Std.Usize)) (k j : Nat) :
    ((presR L slots k j).map Prod.fst).Nodup := by
  simp only [presR, List.map_filterMap]
  apply List.Nodup.filterMap _ List.nodup_range
  intro a a' b ha ha'
  simp only [Option.map_map, Option.mem_def, Option.map_eq_some_iff] at ha ha'
  obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := ha'; simpa using h.symm

/-- The entry at place `(presR t).length` of `presR j` is position `t`, if it is provided. -/
theorem presR_get (L : List CS) (slots : List (Option Std.Usize)) (k t j : Nat) (htj : t < j)
    (c : CS) (hc : sv L slots (k + t) = some c) :
    (presR L slots k j)[(presR L slots k t).length]? = some (t, c.shard) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [presR_succ]
    by_cases h : t < j
    · rw [List.getElem?_append_left (by
        have := ih h
        exact (List.getElem?_eq_some_iff.1 this).1)]
      exact ih h
    · have : t = j := by omega
      subst this
      rw [List.getElem?_append_right (le_refl _), hc]; simp

theorem reconstruct_spec (k m : Std.Usize) (chunks : Slice CS) (slots : Slice (Option Std.Usize))
    (provided : Slice (Std.Usize × Shard)) (hkm : k.val + m.val ≤ slots.length)
    (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length)
    (hpl : provided.length < k.val)
    (hprov : provided.val.map (fun q => (q.1.val, q.2)) = prov chunks.val slots.val k.val) :
    rules.reconstruct (MB hi ci) model k m chunks slots provided ⦃ r =>
      (∀ p, r = .Ok p → ∃ w ∈ table model, WF w (k.val + m.val) ∧ p.1.val = w ∧
        KnownOK chunks.val slots.val (k.val + m.val) w p.2.val) ∧
      (MDS (table model) (k.val + m.val) k.val →
        k.val ≤ provided.length + (presR chunks.val slots.val k.val m.val).length →
        ∀ w ∈ table model, WF w (k.val + m.val) →
        Agree chunks.val slots.val (k.val + m.val) w → ∃ p, r = .Ok p ∧ p.1.val = w) ⦄ := by
  have hpos : ∀ q ∈ provided.val, q.1.val < k.val ∧
      ∃ c, sv chunks.val slots.val q.1.val = some c ∧ q.2 = c.shard := by
    intro q hq
    have : (q.1.val, q.2) ∈ prov chunks.val slots.val k.val := by
      rw [← hprov]; exact List.mem_map_of_mem hq
    exact (mem_prov _ _ _ _).1 this
  unfold rules.reconstruct
  step*
  have hkv : keep.val = k.val - provided.length := by rw [keep_post]; simp
  apply WP.spec_bind (known0_loop_spec k chunks slots (alloc.vec.Vec.new _) 0#usize (by omega) hok
    (by simp) (by simp [knownL]))
  intro known hknown
  apply WP.spec_bind (reconstruct_loop1_spec hi ci k m chunks slots keep known (alloc.vec.Vec.new _)
    0#usize hkm hn hok (by simp) (knownL chunks.val slots.val k.val) (by simp [knownL])
    (by rw [hknown]; simp [knownR]) (by simp [presR]))
  rintro ⟨known1, recs⟩ ⟨hk1, hrc⟩
  have hrmem : ∀ q ∈ recs.val, (q.1.val, q.2) ∈ (presR chunks.val slots.val k.val m.val).take keep.val := by
    intro q hq; rw [← hrc]; exact List.mem_map_of_mem hq
  have hrpos : ∀ q ∈ recs.val, q.1.val < m.val ∧
      ∃ c, sv chunks.val slots.val (k.val + q.1.val) = some c ∧ q.2 = c.shard := by
    intro q hq
    exact (mem_presR _ _ _ _ _).1 (List.mem_of_mem_take (hrmem q hq))
  have hr := recover_spec hi ci model k m provided (alloc.vec.Vec.deref recs) (by scalar_tac)
    (fun q hq => (hpos q hq).1) (fun q hq => (hrpos q (by simpa using hq)).1)
  apply WP.spec_bind hr
  intro r hr'
  -- a codeword that agrees with the slots passes through the shards fed to the code
  have hthrough : ∀ w : List Shard, w.length = k.val + m.val →
      Agree chunks.val slots.val (k.val + m.val) w →
      Through w 0 provided.val ∧ Through w k.val (alloc.vec.Vec.deref recs).val := by
    intro w hwl hag
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨hq1, c, hc, hq2⟩ := hpos q hq
      rw [Nat.zero_add, hag _ (by omega) c hc, hq2]
    · simp only [basic.deref_val] at hq
      obtain ⟨hq1, c, hc, hq2⟩ := hrpos q hq
      rw [hag _ (by omega) c hc, hq2]
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨fun p hp => (nomatch hp), fun hmds hcount w hw hwf hag => ?_⟩
    exact absurd (hthrough w hwf.1 hag) (hr' w hw hwf)
  | Ok word =>
    obtain ⟨hw, hwf, hth0, hthk⟩ := hr'
    simp only []
    step*
    · exfalso
      have hb : (word.len != i2) = true := by assumption
      have : word.len = i2 := by
        apply UScalar.eq_of_val_eq; rw [i2_post]; simpa [alloc.vec.Vec.len] using hwf.1
      simp [this] at hb
    · refine ⟨fun p hp => ?_, fun hmds hcount w hw' hwf' hag => ⟨_, rfl, ?_⟩⟩
      · injection hp with hp; subst hp
        refine ⟨word.val, hw, hwf, rfl, ?_, ?_⟩
        · rw [hk1]; simp [knownL, knownR]
        · intro i hi d hd
          rw [hk1] at hd
          by_cases hik : i < k.val
          · rw [List.getElem?_append_left (by simp [knownL]; exact hik)] at hd
            simp only [knownL, List.getElem?_map, List.getElem?_range hik, Option.map_some] at hd
            cases hsv : sv chunks.val slots.val i with
            | none => simp [hsv] at hd
            | some c =>
              simp [hsv] at hd
              refine ⟨c, rfl, hd, ?_⟩
              have : ((i, c.shard) : Nat × Shard) ∈ prov chunks.val slots.val k.val :=
                (mem_prov _ _ _ _).2 ⟨hik, c, hsv, rfl⟩
              rw [← hprov] at this
              obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
              have := hth0 q hq
              simp only [Prod.mk.injEq] at hqe
              rw [Nat.zero_add, hqe.1, hqe.2] at this
              exact this
          · rw [List.getElem?_append_right (by simp [knownL]; omega)] at hd
            simp only [knownL, List.length_map, List.length_range, knownR, List.getElem?_map,
              List.getElem?_range (show i - k.val < m.val by omega), Option.map_some] at hd
            cases hsv : sv chunks.val slots.val (k.val + (i - k.val)) with
            | none => simp [hsv] at hd
            | some c =>
              simp only [hsv] at hd
              split at hd
              · rename_i hlt
                simp at hd
                rw [show k.val + (i - k.val) = i by omega] at hsv
                refine ⟨c, hsv, hd, ?_⟩
                have hin : ((i - k.val, c.shard) : Nat × Shard) ∈
                    (presR chunks.val slots.val k.val m.val).take keep.val := by
                  apply List.mem_iff_getElem?.2
                  refine ⟨(presR chunks.val slots.val k.val (i - k.val)).length, ?_⟩
                  rw [List.getElem?_take_of_lt hlt]
                  exact presR_get _ _ _ _ _ (by omega) c (by rw [show k.val + (i - k.val) = i by omega]; exact hsv)
                rw [← hrc] at hin
                obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hin
                have := hthk q (by simpa using hq)
                simp only [Prod.mk.injEq] at hqe
                rw [hqe.1, hqe.2, show k.val + (i - k.val) = i by omega] at this
                exact this
              · simp at hd
      · -- the recovered codeword is the one that agrees with the slots
        obtain ⟨tw0, twk⟩ := hthrough w hwf'.1 hag
        have hA : provided.val.map (fun q => q.1.val) = (prov chunks.val slots.val k.val).map Prod.fst := by
          rw [← hprov]; simp
        have hB : recs.val.map (fun q => k.val + q.1.val) =
            ((presR chunks.val slots.val k.val m.val).take keep.val).map (fun q => k.val + q.1) := by
          rw [← hrc]; simp
        have hlenB : recs.length = keep.val := by
          have := congrArg List.length hrc
          simp only [List.length_map, List.length_take] at this
          simp only [alloc.vec.Vec.length]; omega
        refine (hmds w hw' word.val hw hwf' hwf
          (provided.val.map (fun q => q.1.val) ++ recs.val.map (fun q => k.val + q.1.val)) ?_ ?_ ?_).symm
        · rw [List.nodup_append]
          refine ⟨by rw [hA]; exact prov_fst_nodup _ _ _, ?_, ?_⟩
          · rw [hB]
            have hn := ((presR_fst_nodup chunks.val slots.val k.val m.val).sublist
              ((List.take_sublist keep.val _).map Prod.fst))
            rw [show ((presR chunks.val slots.val k.val m.val).take keep.val).map (fun q => k.val + q.1) =
              (((presR chunks.val slots.val k.val m.val).take keep.val).map Prod.fst).map (fun t => k.val + t)
              by simp only [List.map_map]; rfl]
            exact hn.map (fun a b h => by simpa using h)
          · intro a ha b hb hab
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
            obtain ⟨q', _, rfl⟩ := List.mem_map.1 hb
            have := (hpos q hq).1
            omega
        · simp only [List.length_append, List.length_map]
          simp only [alloc.vec.Vec.length] at hlenB
          rw [hlenB, hkv]
          have : provided.length = provided.val.length := rfl
          omega
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            refine ⟨by have := (hpos q hq).1; omega, ?_⟩
            have a := tw0 q hq; have b := hth0 q hq
            rw [Nat.zero_add] at a b; rw [a, b]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            refine ⟨by have := (hrpos q hq).1; omega, ?_⟩
            have a := twk q (by simpa using hq); have b := hthk q (by simpa using hq)
            rw [a, b]

end

end commonware_verification_coding.formal.decodespec
