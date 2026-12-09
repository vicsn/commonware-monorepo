module

public import CommonwareCoding.Unique

/-! # Decode ignores the order of its shards

Proves `decode_ignores_order` of `coding/src/reed_solomon/formal/claims.rs`. Checked; nothing here is
trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.order
open collect steps modelspec layout decodespec decodemain unique

/-- With distinct indices below `total`, the slots of `collect` give each position the shard with
that index. -/
theorem sv_iff (L : List CS) (total : Nat) (s : List (Option Std.Usize))
    (hs : Slots L total L.length s) (hnd : (L.map (fun c => c.index)).Nodup)
    (hlt : ∀ c ∈ L, c.index.val < total) (i : Nat) (c : CS) :
    sv L s i = some c ↔ c ∈ L ∧ c.index.val = i := by
  constructor
  · intro h
    unfold sv at h
    split at h
    · rename_i p hp
      obtain ⟨hi, hsi⟩ := List.getElem?_eq_some_iff.1 hp
      obtain ⟨hpl, -, hidx⟩ := (hs.2 i hi).1 p hsi
      rw [List.getElem?_eq_getElem hpl] at h
      injection h with h
      subst h
      exact ⟨List.getElem_mem _, hidx⟩
    · cases h
  · rintro ⟨hc, hci⟩
    have hi : i < s.length := by rw [hs.1, ← hci]; exact hlt c hc
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
    cases hsi : s[i] with
    | none =>
      exact absurd hci ((hs.2 i hi).2 hsi q hq hq)
    | some p =>
      obtain ⟨hpl, -, hidx⟩ := (hs.2 i hi).1 p hsi
      have heq : L[p.val] = L[q] := by
        apply List.inj_on_of_nodup_map hnd (List.getElem_mem _) (List.getElem_mem _)
        apply UScalar.eq_of_val_eq
        rw [hidx, hci]
      simp [sv, List.getElem?_eq_getElem hi, hsi, List.getElem?_eq_getElem hpl, heq]

/-- Permuted shards with distinct indices give every position the same shard. -/
theorem sv_eq (L L' : List CS) (hp : L.Perm L') (total : Nat) (s s' : List (Option Std.Usize))
    (hs : Slots L total L.length s) (hs' : Slots L' total L'.length s')
    (hnd : (L.map (fun c => c.index)).Nodup) (hlt : ∀ c ∈ L, c.index.val < total) :
    sv L s = sv L' s' := by
  have hnd' : (L'.map (fun c => c.index)).Nodup := (hp.map _).nodup_iff.1 hnd
  have hlt' : ∀ c ∈ L', c.index.val < total := fun c hc => hlt c (hp.mem_iff.2 hc)
  funext i
  apply Option.ext
  intro c
  rw [sv_iff L total s hs hnd hlt, sv_iff L' total s' hs' hnd' hlt', hp.mem_iff]

theorem knownL_congr (L L' : List CS) (s s' : List (Option Std.Usize)) (h : sv L s = sv L' s')
    (n : Nat) : knownL L s n = knownL L' s' n := by
  simp only [knownL, h]

theorem knownR_congr (L L' : List CS) (s s' : List (Option Std.Usize)) (h : sv L s = sv L' s')
    (k keep j : Nat) : knownR L s k keep j = knownR L' s' k keep j := by
  unfold knownR presR; rw [h]

theorem presR_congr (L L' : List CS) (s s' : List (Option Std.Usize)) (h : sv L s = sv L' s')
    (k j : Nat) : presR L s k j = presR L' s' k j := by
  simp only [presR, h]

theorem prov_congr (L L' : List CS) (s s' : List (Option Std.Usize)) (h : sv L s = sv L' s')
    (k : Nat) : prov L s k = prov L' s' k := by
  simp only [prov, h]

theorem vec_ext {α : Type _} (a b : alloc.vec.Vec α) (h : a.val = b.val) : a = b := by
  rw [alloc.vec.Vec.eq_iff]; exact h

theorem pair_map_inj {α : Type _} (a b : List (Std.Usize × α))
    (h : a.map (fun q => (q.1.val, q.2)) = b.map (fun q => (q.1.val, q.2))) : a = b := by
  refine List.map_injective_iff.2 ?_ h
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ e
  simp only [Prod.mk.injEq] at e
  rw [UScalar.eq_of_val_eq e.1, e.2]

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)

theorem reencode_loop1_congr (k m : Std.Usize) (L L' : Slice CS) (sl sl' : Slice (Option Std.Usize))
    (word recs : alloc.vec.Vec Shard) (hkm : k.val + m.val ≤ sl.length)
    (hkm' : k.val + m.val ≤ sl'.length) (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < sl.length) p, sl.val[j] = some p → p.val < L.length)
    (hok' : ∀ j (hj : j < sl'.length) p, sl'.val[j] = some p → p.val < L'.length)
    (hrec : recs.length = m.val) (horig : word.val.length = k.val)
    (hsv : sv L.val sl.val = sv L'.val sl'.val) :
    rules.reencode_loop1 (MB hi ci) model k m L sl word recs 0#usize =
      rules.reencode_loop1 (MB hi ci) model k m L' sl' word recs 0#usize := by
  have h1 := reencode_loop1_spec hi ci model k m L sl word recs 0#usize hkm hn hok hrec (by simp)
    word.val horig (by simp) (by intro t ht; simp at ht)
  have h2 := reencode_loop1_spec hi ci model k m L' sl' word recs 0#usize hkm' hn hok' hrec (by simp)
    word.val horig (by simp) (by intro t ht; simp at ht)
  rw [knownL_congr _ _ _ _ hsv] at h1
  simp only [hsv] at h1
  obtain ⟨v, hv, pv⟩ := exists_of_spec h1
  obtain ⟨v', hv', pv'⟩ := exists_of_spec h2
  rw [hv, hv']
  congr 1
  cases v with
  | Ok p =>
    cases v' with
    | Ok p' =>
      obtain ⟨a1, -, a2⟩ := pv
      obtain ⟨b1, -, b2⟩ := pv'
      congr 1
      exact Prod.ext (vec_ext _ _ (by rw [a1, b1])) (vec_ext _ _ (by rw [a2, b2]))
    | Err e =>
      exfalso
      obtain ⟨-, t, ht, c, hc, hne⟩ := pv'
      exact hne (pv.2.1 t ht c hc)
  | Err e =>
    cases v' with
    | Ok p' =>
      exfalso
      obtain ⟨-, t, ht, c, hc, hne⟩ := pv
      exact hne (pv'.2.1 t ht c hc)
    | Err e' => rw [pv.1, pv'.1]

theorem reencode_congr (k m : Std.Usize) (L L' : Slice CS) (sl sl' : Slice (Option Std.Usize))
    (provided : Slice (Std.Usize × Shard)) (hkm : k.val + m.val ≤ sl.length)
    (hkm' : k.val + m.val ≤ sl'.length) (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < sl.length) p, sl.val[j] = some p → p.val < L.length)
    (hok' : ∀ j (hj : j < sl'.length) p, sl'.val[j] = some p → p.val < L'.length)
    (hpl : provided.length = k.val) (hsv : sv L.val sl.val = sv L'.val sl'.val) :
    rules.reencode (MB hi ci) model k m L sl provided =
      rules.reencode (MB hi ci) model k m L' sl' provided := by
  unfold rules.reencode
  obtain ⟨word, hw, hwv⟩ := exists_of_spec (reencode_loop0_spec hi ci k provided
    (alloc.vec.Vec.new _) 0#usize (by simp [hpl]) (by simp) (by simp))
  obtain ⟨r, hr, -⟩ := exists_of_spec (encode_spec hi ci model k m (alloc.vec.Vec.deref word)
    (by scalar_tac))
  simp only [MB, formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple] at hr
  simp only [hw, hr, bind_tc_ok, bind_ok]
  cases r with
  | Err e => rfl
  | Ok rec =>
    simp only []
    split
    · rfl
    · rename_i hne
      apply reencode_loop1_congr hi ci model k m L L' sl sl' word rec hkm hkm' hn hok hok' _ _ hsv
      · simp only [bne_iff_ne, ne_eq, not_not] at hne
        have := congrArg UScalar.val hne
        simpa [alloc.vec.Vec.len] using this
      · rw [hwv, List.take_of_length_le (by simp [hpl])]; simp [hpl]

theorem reconstruct_congr (k m : Std.Usize) (L L' : Slice CS) (sl sl' : Slice (Option Std.Usize))
    (provided : Slice (Std.Usize × Shard)) (hkm : k.val + m.val ≤ sl.length)
    (hkm' : k.val + m.val ≤ sl'.length) (hn : k.val + m.val ≤ 65535)
    (hok : ∀ j (hj : j < sl.length) p, sl.val[j] = some p → p.val < L.length)
    (hok' : ∀ j (hj : j < sl'.length) p, sl'.val[j] = some p → p.val < L'.length)
    (hpl : provided.length < k.val) (hsv : sv L.val sl.val = sv L'.val sl'.val) :
    rules.reconstruct (MB hi ci) model k m L sl provided =
      rules.reconstruct (MB hi ci) model k m L' sl' provided := by
  unfold rules.reconstruct
  have hsub : (k - Slice.len provided) ⦃ z => z.val = k.val - provided.length ⦄ := by
    step*
  obtain ⟨keep, hkeep, -⟩ := exists_of_spec hsub
  obtain ⟨kn, hkn, hknv⟩ := exists_of_spec (known0_loop_spec k L sl (alloc.vec.Vec.new _) 0#usize
    (by omega) hok (by simp) (by simp [knownL]))
  obtain ⟨kn', hkn', hknv'⟩ := exists_of_spec (known0_loop_spec k L' sl' (alloc.vec.Vec.new _) 0#usize
    (by omega) hok' (by simp) (by simp [knownL]))
  have ekn : kn = kn' := vec_ext _ _ (by rw [hknv, hknv', knownL_congr _ _ _ _ hsv])
  subst ekn
  obtain ⟨q, hq, hq1, hq2⟩ := exists_of_spec (reconstruct_loop1_spec hi ci k m L sl keep kn
    (alloc.vec.Vec.new _) 0#usize hkm hn hok (by simp) (knownL L.val sl.val k.val) (by simp [knownL])
    (by rw [hknv]; simp [knownR]) (by simp [presR]))
  obtain ⟨q', hq', hq1', hq2'⟩ := exists_of_spec (reconstruct_loop1_spec hi ci k m L' sl' keep kn
    (alloc.vec.Vec.new _) 0#usize hkm' hn hok' (by simp) (knownL L.val sl.val k.val) (by simp [knownL])
    (by rw [hknv]; simp [knownR]) (by simp [presR]))
  have eq : q = q' := by
    refine Prod.ext (vec_ext _ _ ?_) (vec_ext _ _ (pair_map_inj _ _ ?_))
    · rw [hq1, hq1', knownR_congr _ _ _ _ hsv]
    · rw [hq2, hq2', presR_congr _ _ _ _ hsv]
  subst eq
  simp only [hkeep, hkn, hkn', hq, hq', bind_tc_ok, bind_ok]

end

/-- Decode gets past `collect`: the shards are nonempty, all have the first one's width, are
checked against `root`, have indices below `total`, and no index repeats. -/
def G (root : Digest) (total : Nat) (L : List CS) : Prop :=
  ∃ c0, L.head? = some c0 ∧ (∀ c ∈ L, Fine root c0.shard.length total c) ∧
    (L.map (fun c => c.index)).Nodup

theorem G_perm (root : Digest) (total : Nat) (L L' : List CS) (hp : L.Perm L')
    (h : G root total L) : G root total L' := by
  obtain ⟨c0, h0, hf, hnd⟩ := h
  cases L' with
  | nil => simp at hp; subst hp; simp at h0
  | cons c0' L'' =>
    refine ⟨c0', rfl, ?_, (hp.map _).nodup_iff.1 hnd⟩
    have hw : c0'.shard.length = c0.shard.length :=
      (hf c0' (hp.mem_iff.2 (List.mem_cons_self))).2.1
    intro c hc
    rw [hw]
    exact hf c (hp.mem_iff.2 hc)

/-- Reordering the shards by a permutation of their places permutes them. -/
theorem reorder_perm (L : List CS) (order : List Std.Usize) (R : List CS)
    (hl : order.length = L.length) (hnd : (order.map (fun i => i.val)).Nodup)
    (hlt : ∀ x ∈ order, x.val < L.length) (hrl : R.length = order.length)
    (hr : ∀ j (h1 : j < R.length) (h2 : j < order.length),
      ∃ (h3 : order[j].val < L.length), R[j] = L[order[j].val]) :
    L.Perm R := by
  have ho : (order.map (fun i => i.val)).Perm (List.range L.length) := by
    apply (hnd.subperm _).perm_of_length_le
    · simp [hl]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hlt y hy)
  have h1 : (List.range L.length).map (fun i => L[i]?) = L.map some := by
    apply List.ext_getElem? ; intro i
    by_cases h : i < L.length
    · simp [h]
    · simp [h]
  have h2 : (order.map (fun i => i.val)).map (fun i => L[i]?) = R.map some := by
    apply List.ext_getElem?; intro j
    by_cases h : j < order.length
    · obtain ⟨h3, h4⟩ := hr j (by omega) h
      simp [h, h3, h4, show j < R.length by omega]
    · simp [h, show ¬ j < R.length by omega]
  have := (ho.map (fun i => L[i]?)).symm
  rw [h1, h2] at this
  have := this.filterMap id
  simpa using this

attribute [local step] codeword_fits_spec collect_spec

section
variable {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest) (ci : formal.environment.model.Commitment C T P)
  (model : formal.environment.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f (alloc.vec.Vec.deref s)))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

include hf hbd hrt in
/-- Decode returns, and fails unless its shards pass `collect`. -/
theorem decode_tot (total min : Std.U16) (h0 : 0 < min.val) (h1 : min.val < total.val)
    (root : Digest) (chunks : Slice CS) :
    rules.decode (MB hi ci) model total min root chunks ⦃ r =>
      ¬ G root total.val chunks.val → ∃ e, r = .Err e ⦄ := by
  unfold rules.decode
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq]
  step*
  have hr : r = .Ok slots := by assumption
  rw [hr] at r_post
  obtain ⟨hfine, hnd, hsl⟩ := r_post
  have hne : 0 < chunks.val.length := by
    have hb : ¬ b1 = true := by assumption
    rw [b1_post] at hb; simp only [Slice.length] at hb; omega
  have hG : G root total.val chunks.val := by
    refine ⟨chunks.val[0], by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne], ?_, hnd⟩
    have : s.len.val = (chunks.val[0]).shard.length := by
      rw [s_post, c_post]; simp [Slice.len, Slice.length]
    rw [← this]; exact hfine
  have hnv : n.val = total.val := by rw [n_post]; scalar_tac
  have hkv : k.val = min.val := by rw [k_post]; scalar_tac
  have hslen : slots.length = total.val := hsl.1
  have hslen' : slots.val.length = total.val := hsl.1
  have hnkm : n.val = k.val + m.val := by omega
  have hok : ∀ j (hj : j < slots.length) p, slots.val[j] = some p → p.val < chunks.length := by
    intro j hj p h; obtain ⟨hp, -, -⟩ := (hsl.2 j hj).1 p h; exact hp
  have hfit : n.val * s.len.val ≤ Usize.max / 2 := by rwa [← b2_post]
  apply WP.spec_bind (decode_loop_spec hi ci chunks k slots (alloc.vec.Vec.new _) 0#usize
    (by simp only [alloc.vec.Vec.length] at hslen ⊢; omega) (by simp) hok (by simp [prov]))
  intro provided hprov
  refine WP.spec_bind (Pₘ := fun rb => ∀ p, rb = .Ok p → ∃ w ∈ table model,
    WF w (k.val + m.val) ∧ p.1.val = w ∧ KnownOK chunks.val slots.val (k.val + m.val) w p.2.val) ?_ ?_
  · split
    · rename_i hpk
      apply WP.spec_mono (reencode_spec hi ci model k m chunks (alloc.vec.Vec.deref slots)
        (alloc.vec.Vec.deref provided) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega) (by scalar_tac)
        (by simpa using hok) (by
          have := congrArg UScalar.val hpk
          simpa [alloc.vec.Vec.len] using this) (by simpa using hprov))
      rintro rb ⟨hs1, -⟩ p hp
      obtain ⟨w, hw, hwf, hp1, -, hkn⟩ := hs1 p hp
      exact ⟨w, hw, hwf, hp1, by simpa using hkn⟩
    · rename_i hpk
      have hpl : provided.length < k.val := by
        have := congrArg List.length hprov
        simp only [List.length_map] at this
        have h2 := prov_length chunks.val slots.val k.val
        have h3 : provided.length ≠ k.val := fun e => hpk (by
          apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using e)
        simp only [alloc.vec.Vec.length] at h3 ⊢; omega
      apply WP.spec_mono (reconstruct_spec hi ci model k m chunks (alloc.vec.Vec.deref slots)
        (alloc.vec.Vec.deref provided) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega) (by scalar_tac)
        (by simpa using hok) (by simpa using hpl) (by simpa using hprov))
      rintro rb ⟨hs1, -⟩ p hp
      obtain ⟨w, hw, hwf, hp1, hkn⟩ := hs1 p hp
      exact ⟨w, hw, hwf, hp1, by simpa using hkn⟩
  · intro rb hrb
    cases rb with
    | Err e => simp
    | Ok p =>
      obtain ⟨w, hw, hwf, hp1, hkn⟩ := hrb p rfl
      obtain ⟨word, known⟩ := p
      simp only [] at hp1 hkn ⊢
      have hwl : word.length = k.val + m.val := by
        simp only [alloc.vec.Vec.length]; rw [hp1]; exact hwf.1
      have hwl' : word.val.length = k.val + m.val := hwl
      apply WP.spec_bind (extract_data_spec hi ci model (alloc.vec.Vec.deref word) k s.len
        (by omega) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega) (by
          have : k.val < n.val := by omega
          have : k.val * s.len.val ≤ n.val * s.len.val := Nat.mul_le_mul_right _ (by omega)
          scalar_tac))
      rintro r1 -
      cases r1 with
      | Err e => simp
      | Ok d =>
        simp only []
        apply WP.spec_bind (verify_commitment_spec hi ci model f hf bd hbd rt hrt root
          (alloc.vec.Vec.deref word) (alloc.vec.Vec.deref known) (by simp [hkn.1, hwl]))
        rintro r2 -
        cases r2 with
        | Err e => simp
        | Ok u =>
          simp only [WP.spec_ok]
          intro h; exact absurd hG h
/-- Past `collect`, decode reads the shards only through `sv`, which a permutation keeps. -/
theorem decode_eq (total min : Std.U16) (h0 : 0 < min.val) (h1 : min.val < total.val)
    (root : Digest) (L L' : Slice CS) (hp : L.val.Perm L'.val) (hG : G root total.val L.val) :
    rules.decode (MB hi ci) model total min root L =
      rules.decode (MB hi ci) model total min root L' := by
  obtain ⟨c0, hc0, hfine, hnd⟩ := hG
  have hne : 0 < L.val.length := by
    cases hL : L.val with
    | nil => rw [hL] at hc0; simp at hc0
    | cons _ _ => simp
  have hne' : 0 < L'.val.length := by rw [← hp.length_eq]; exact hne
  have hsub : (UScalar.cast .Usize total - UScalar.cast .Usize min) ⦃ z => z.val = total.val - min.val ⦄ := by
    step*
  obtain ⟨m, hm, hmv⟩ := exists_of_spec hsub
  have hgt : total > min := by scalar_tac
  have hpos : min > 0#u16 := by scalar_tac
  unfold rules.decode
  simp only [formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq, massert, hgt, hpos, hm, ite_true, lift, bind_tc_ok, bind_ok]
  have he : ∀ X : Slice CS, 0 < X.val.length → core.slice.Slice.is_empty X = ok false := by
    intro X hX
    simp [core.slice.Slice.is_empty]
    exact List.ne_nil_of_length_pos hX
  have hby : ∀ x : Shard,
      formal.environment.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.bytes
        hi ci model x = ok (alloc.vec.Vec.deref x) := fun x => eq_of_spec (basic.bytes_spec hi ci model x)
  have hm0 : L.val[0] ∈ L.val := List.getElem_mem _
  have hm0' : L'.val[0] ∈ L.val := hp.mem_iff.2 (List.getElem_mem _)
  have hW : (alloc.vec.Vec.deref (L'.val[0]).shard).len = (alloc.vec.Vec.deref (L.val[0]).shard).len := by
    apply UScalar.eq_of_val_eq
    have a := (hfine _ hm0).2.1
    have b := (hfine _ hm0').2.1
    simp only [Slice.len_val, basic.deref_length]
    rw [a, b]
  have hlen : L'.len = L.len := by
    apply UScalar.eq_of_val_eq; simp [Slice.len_val, Slice.length, hp.length_eq]
  generalize hWd : (alloc.vec.Vec.deref (L.val[0]).shard).len = W at hW
  have hWv : W.val = c0.shard.length := by
    rw [← hWd]; simp only [Slice.len_val, basic.deref_length]; exact (hfine _ hm0).2.1
  have hfine' : ∀ c ∈ L'.val, Fine root W.val total.val c := by
    intro c hc; rw [hWv]; exact hfine c (hp.mem_iff.2 hc)
  have hnd' : (L'.val.map (fun c => c.index)).Nodup := (hp.map _).nodup_iff.1 hnd
  obtain ⟨r, hr, hrp⟩ := exists_of_spec (collect_spec hi ci model total root W L)
  obtain ⟨r', hr', hrp'⟩ := exists_of_spec (collect_spec hi ci model total root W L')
  cases r with
  | Err e => exact absurd ⟨fun c hc => hWv ▸ hfine c hc, hnd⟩ hrp.1
  | Ok s =>
  cases r' with
  | Err e => exact absurd ⟨hfine', hnd'⟩ hrp'.1
  | Ok s' =>
  have hi0 : L.index_usize 0#usize = ok L.val[0] := by simpa using slice_index_ok L 0#usize (by simpa using hne)
  have hi0' : L'.index_usize 0#usize = ok L'.val[0] := by simpa using slice_index_ok L' 0#usize (by simpa using hne')
  simp only [he L hne, he L' hne', Bool.false_eq_true, ite_false, hi0, hi0', hby, hW, hWd, hr, hr', hlen, bind_tc_ok, bind_ok]
  obtain ⟨-, -, hsl⟩ := hrp
  obtain ⟨-, -, hsl'⟩ := hrp'
  have hlt : ∀ c ∈ L.val, c.index.val < total.val := fun c hc => (hfine c hc).2.2
  have hsv : sv L.val s.val = sv L'.val s'.val :=
    sv_eq L.val L'.val hp total.val s.val s'.val hsl hsl' hnd hlt
  have hkv : (UScalar.cast UScalarTy.Usize min).val = min.val := by scalar_tac
  have hslen : s.val.length = total.val := hsl.1
  have hslen' : s'.val.length = total.val := hsl'.1
  have hok : ∀ j (hj : j < s.length) p, s.val[j] = some p → p.val < L.length := by
    intro j hj p h; obtain ⟨hp, -, -⟩ := (hsl.2 j hj).1 p h; exact hp
  have hok' : ∀ j (hj : j < s'.length) p, s'.val[j] = some p → p.val < L'.length := by
    intro j hj p h; obtain ⟨hp, -, -⟩ := (hsl'.2 j hj).1 p h; exact hp
  obtain ⟨Pv, hPv, hPvv⟩ := exists_of_spec (decode_loop_spec hi ci L (UScalar.cast UScalarTy.Usize min) s
    (alloc.vec.Vec.new _) 0#usize (by simp only [alloc.vec.Vec.length]; omega) (by simp) hok (by simp [prov]))
  obtain ⟨Pv', hPv', hPvv'⟩ := exists_of_spec (decode_loop_spec hi ci L' (UScalar.cast UScalarTy.Usize min) s'
    (alloc.vec.Vec.new _) 0#usize (by simp only [alloc.vec.Vec.length]; omega) (by simp) hok' (by simp [prov]))
  have ePv : Pv' = Pv := vec_ext _ _ (pair_map_inj _ _ (by rw [hPvv, hPvv', prov_congr _ _ _ _ hsv]))
  subst ePv
  simp only [hPv, hPv', bind_tc_ok, bind_ok]
  have hkm : (UScalar.cast UScalarTy.Usize min).val + m.val ≤ (alloc.vec.Vec.deref s).length := by
    simp only [basic.deref_length, alloc.vec.Vec.length]; omega
  have hkm' : (UScalar.cast UScalarTy.Usize min).val + m.val ≤ (alloc.vec.Vec.deref s').length := by
    simp only [basic.deref_length, alloc.vec.Vec.length]; omega
  have hn : (UScalar.cast UScalarTy.Usize min).val + m.val ≤ 65535 := by scalar_tac
  by_cases hPk : Pv'.len = UScalar.cast UScalarTy.Usize min
  · simp only [hPk, ite_true]
    rw [reencode_congr hi ci model _ m L L' (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref s')
      (alloc.vec.Vec.deref Pv') hkm hkm' hn (by simpa using hok) (by simpa using hok') (by
        have := congrArg UScalar.val hPk
        simpa [alloc.vec.Vec.len] using this) (by simpa using hsv)]
  · have hpl : (alloc.vec.Vec.deref Pv').length < (UScalar.cast UScalarTy.Usize min).val := by
      have := congrArg List.length hPvv
      simp only [List.length_map] at this
      have h2 := prov_length L.val s.val (UScalar.cast UScalarTy.Usize min).val
      have h3 : Pv'.length ≠ (UScalar.cast UScalarTy.Usize min).val := fun e => hPk (by
        apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using e)
      simp only [basic.deref_length, alloc.vec.Vec.length] at h3 ⊢; omega
    simp only [hPk, ite_false]
    rw [reconstruct_congr hi ci model _ m L L' (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref s')
      (alloc.vec.Vec.deref Pv') hkm hkm' hn (by simpa using hok) (by simpa using hok') hpl
      (by simpa using hsv)]

end

/-- `decode_ignores_order` holds: decoding a permutation of the shards gives the same payload, or both
decodes fail. -/
theorem decode_ignores_order_true {H C T P : Type _} (hi : formal_hash.Hash H Shard Digest)
    (ci : formal.environment.model.Commitment C T P)
    (model : formal.environment.model.Model H C)
    (input : formal.claims.inputs.DecodeIgnoresOrder)
    (hh : ∀ x s, ∃ v, hi.hash x s = ok v) (hb : ∀ x s, ∃ v, ci.build x s = ok v)
    (hr : ∀ x t, ∃ v, ci.root x t = ok v) :
    formal.claims.decode_ignores_order hi ci model input = ok true := by
  rcases input with ⟨⟨total, min⟩, root, chunks, order⟩
  obtain ⟨f, hf⟩ := basic.hash_total hi model.hasher (hh _)
  obtain ⟨bd, hbd⟩ := pure_of_total (ci.build model.commitment) (hb _)
  obtain ⟨rt, hrt⟩ := pure_of_total (ci.root model.commitment) (hr _)
  apply eq_true_of_spec
  unfold formal.claims.decode_ignores_order
  dsimp only
  generalize alloc.vec.Vec.deref chunks = chunks
  generalize alloc.vec.Vec.deref order = order
  rw [valid_eq]
  by_cases hval : 0 < min.val ∧ min.val < total.val
  swap
  · simp [hval]
  simp only [hval, and_self, decide_true, ite_true, bind_tc_ok, bind_ok]
  apply WP.spec_bind (permutation_spec order (Slice.len chunks))
  intro b hpb
  split
  swap
  · simp
  rename_i hbt
  obtain ⟨hol, hond, holt⟩ := hpb hbt
  have hlen : (Slice.len chunks).val = chunks.val.length := by simp [Slice.len_val, Slice.length]
  rw [hlen] at hol holt
  apply WP.spec_bind (reorder_spec chunks order (by simpa using holt))
  intro R ⟨hRl, hR⟩
  have hperm : chunks.val.Perm (alloc.vec.Vec.deref R).val := by
    rw [basic.deref_val]
    exact reorder_perm chunks.val order.val R.val hol hond holt hRl hR
  obtain ⟨r, hr1, hr2⟩ := exists_of_spec (decode_tot hi ci model f hf bd hbd rt hrt total min hval.1
    hval.2 root chunks)
  obtain ⟨r', hr1', hr2'⟩ := exists_of_spec (decode_tot hi ci model f hf bd hbd rt hrt total min hval.1
    hval.2 root (alloc.vec.Vec.deref R))
  by_cases hG : G root total.val chunks.val
  · have he := decode_eq hi ci model total min hval.1 hval.2 root chunks (alloc.vec.Vec.deref R) hperm hG
    have hr1c := he.trans hr1'
    simp only [hr1c, hr1', bind_tc_ok, bind_ok]
    cases r' with
    | Ok x => simp [vec_eq_ok]
    | Err e => simp
  · have hG' : ¬ G root total.val (alloc.vec.Vec.deref R).val := fun h =>
      hG (G_perm _ _ _ _ hperm.symm h)
    obtain ⟨e, rfl⟩ := hr2 hG
    obtain ⟨e', rfl⟩ := hr2' hG'
    simp [hr1, hr1']

end commonware_verification_coding.formal.order
