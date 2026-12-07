module

public import CommonwareCoding.DecodeMain

/-! # When decode succeeds

Decode returns the payload when it gets at least `min` distinct shards of a codeword of the table
that encodes it, checked against the commitment to that codeword. Checked; nothing here is
trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.complete
open collect steps modelspec layout decodespec decodemain

theorem filterMap_length_eq {α β : Type _} (l : List α) (g : α → Option β) :
    (l.filterMap g).length = (l.filter (fun a => (g a).isSome)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases h : g a <;> simp [h, ih]

/-- The provided shards are those at the positions the slots fill. -/
theorem count_present (L : List CS) (slots : List (Option Std.Usize)) (k m : Nat) :
    (prov L slots k).length + (presR L slots k m).length =
      ((List.range (k + m)).filter (fun i => (sv L slots i).isSome)).length := by
  rw [List.range_add, List.filter_append, List.length_append]
  congr 1
  · simp only [prov, filterMap_length_eq, Option.isSome_map]
  · simp only [presR, filterMap_length_eq, Option.isSome_map, List.filter_map, List.length_map]
    rfl

/-- With every index distinct and in range, the slots fill exactly the positions of the shards. -/
theorem present_eq (L : List CS) (total : Nat) (slots : List (Option Std.Usize))
    (hsl : Slots L total L.length slots) (hnd : (L.map (fun c => c.index)).Nodup)
    (hidx : ∀ c ∈ L, c.index.val < total) :
    ((List.range total).filter (fun i => (sv L slots i).isSome)).length = L.length := by
  obtain ⟨hlen, hs⟩ := hsl
  have hF : ((List.range total).filter (fun i => (sv L slots i).isSome)).Nodup :=
    List.nodup_range.filter _
  have hM : (L.map (fun c => c.index.val)).Nodup := by
    have : L.map (fun c => c.index.val) = (L.map (fun c => c.index)).map (fun x => x.val) := by
      simp
    rw [this]
    exact hnd.map (fun a b h => UScalar.eq_of_val_eq h)
  have hperm : ((List.range total).filter (fun i => (sv L slots i).isSome)).Perm
      (L.map (fun c => c.index.val)) := by
    rw [List.perm_ext_iff_of_nodup hF hM]
    intro i
    simp only [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hi, hsome⟩
      unfold sv at hsome
      split at hsome
      · rename_i p hp
        have hil : i < slots.length := by omega
        rw [List.getElem?_eq_getElem hil] at hp
        injection hp with hp
        obtain ⟨hpl, -, hpi⟩ := (hs i hil).1 p hp
        exact ⟨L[p.val], List.getElem_mem _, hpi⟩
      · simp at hsome
    · rintro ⟨c, hc, rfl⟩
      have hi : c.index.val < total := hidx c hc
      refine ⟨hi, ?_⟩
      have hil : c.index.val < slots.length := by omega
      obtain ⟨q, hq, hqc⟩ := List.getElem_of_mem hc
      cases hsq : slots[c.index.val] with
      | none =>
        exact absurd (by rw [hqc]) ((hs _ hil).2 hsq q hq hq)
      | some p =>
        obtain ⟨hpl, -, -⟩ := (hs _ hil).1 p hsq
        simp [sv, List.getElem?_eq_getElem hil, hsq, List.getElem?_eq_getElem hpl]
  rw [hperm.length_eq, List.length_map]

attribute [local step] codeword_fits_spec collect_spec

theorem sv_index (L : List CS) (total j : Nat) (slots : List (Option Std.Usize))
    (hsl : Slots L total j slots) (i : Nat) (c : CS) (h : sv L slots i = some c) :
    c ∈ L ∧ c.index.val = i := by
  unfold sv at h
  split at h
  · rename_i p hp
    have hil : i < slots.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    rw [List.getElem?_eq_getElem hil] at hp
    injection hp with hp
    obtain ⟨hpl, -, hpi⟩ := (hsl.2 i hil).1 p hp
    rw [List.getElem?_eq_getElem hpl] at h
    injection h with h
    subst h
    exact ⟨List.getElem_mem _, hpi⟩
  · cases h

section
variable {H C T P : Type _} (hi : formal.model.Hash H) (ci : formal.model.Commitment C T P)
  (model : formal.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f s))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

include hf hbd hrt in
theorem decode_complete (total min : Std.U16) (h0 : 0 < min.val) (h1 : min.val < total.val)
    (root : Digest) (chunks : Slice CS) (w : List Shard) (hw : w ∈ table model)
    (hwf : WF w total.val) (hmds : MDS (table model) total.val min.val)
    (hch : ∀ c ∈ chunks.val, c.root = root ∧ c.index.val < total.val ∧
      w[c.index.val]? = some c.shard ∧ c.digest = hs f c.shard)
    (hnd : (chunks.val.map (fun c => c.index)).Nodup) (hcnt : min.val ≤ chunks.length)
    (sl : Nat) (hwid : ∀ x ∈ w, x.length = sl) (hsl : sl ≤ 4294967295)
    (hfit : total.val * sl ≤ Usize.max / 2) (d : alloc.vec.Vec Std.U8)
    (henc : Encodes w min.val sl d.val)
    (hroot : ∀ s : Slice Digest, s.val = w.map (hs f) → rt (bd s) = root) :
    rules.decode (MB hi ci) model total min root chunks ⦃ r => r = .Ok d ⦄ := by
  have hdig : ∀ c ∈ chunks.val, c.digest = hs f c.shard := fun c hc => (hch c hc).2.2.2
  have hcw : ∀ c ∈ chunks.val, c.shard.length = sl := by
    intro c hc
    have := (hch c hc).2.2.1
    exact hwid _ (List.mem_of_getElem? this)
  have hne : 0 < chunks.val.length := by simp only [Slice.length] at hcnt; omega
  unfold rules.decode
  simp only [formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq]
  step*
  all_goals have hslen : s.len.val = sl := (by have h1 := hcw c (by rw [c_post]; apply List.getElem_mem); rw [s_post]; simp only [alloc.vec.Vec.length] at h1; simp [h1])
  · exfalso
    have : s.len > 4294967295#usize := by assumption
    scalar_tac
  · have hr : r = .Ok val := basic.branch_continue cf_post (by assumption)
    rw [hr] at r_post
    obtain ⟨hfine, hnd', hsl⟩ := r_post
    have hnv : n.val = total.val := by rw [n_post]; scalar_tac
    have hkv : k.val = min.val := by rw [k_post]; scalar_tac
    have hslen' : val.val.length = total.val := hsl.1
    have hnkm : n.val = k.val + m.val := by omega
    have hok : ∀ j (hj : j < val.length) p, val.val[j] = some p → p.val < chunks.length := by
      intro j hj p h; obtain ⟨hp, -, -⟩ := (hsl.2 j hj).1 p h; exact hp
    apply WP.spec_bind (decode_loop_spec hi ci chunks k val (alloc.vec.Vec.new _) 0#usize
      (by show k.val ≤ val.val.length; omega) (by simp) hok (by simp [prov]))
    intro provided hprov
    have hagree : Agree chunks.val val.val (k.val + m.val) w := by
      intro i hi c hc
      obtain ⟨hcm, hci⟩ := sv_index _ _ _ _ hsl i c hc
      rw [← hci]; exact (hch c hcm).2.2.1
    have hwf' : WF w (k.val + m.val) := by rw [← hnkm, hnv]; exact hwf
    have hmds' : MDS (table model) (k.val + m.val) k.val := by rw [← hnkm, hnv, hkv]; exact hmds
    refine WP.spec_bind (Pₘ := fun rb => ∃ p, rb = .Ok p ∧ p.1.val = w ∧
      KnownOK chunks.val val.val (k.val + m.val) w p.2.val) ?_ ?_
    · split
      · rename_i hpk
        apply WP.spec_mono (reencode_spec hi ci model k m chunks (alloc.vec.Vec.deref val)
          (alloc.vec.Vec.deref provided) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega)
          (by scalar_tac) (by simpa using hok) (by
            have := congrArg UScalar.val hpk
            simpa [alloc.vec.Vec.len] using this) (by simpa using hprov))
        rintro rb ⟨hs1, hs2⟩
        obtain ⟨p, hp, hp1⟩ := hs2 hmds' w hw hwf' (by simpa using hagree)
        obtain ⟨w', -, -, hp1', -, hkn⟩ := hs1 p hp
        rw [hp1] at hp1'; subst hp1'
        exact ⟨p, hp, hp1, by simpa using hkn⟩
      · rename_i hpk
        have hpl : provided.length < k.val := by
          have := congrArg List.length hprov
          simp only [List.length_map] at this
          have h2 := prov_length chunks.val val.val k.val
          have h3 : provided.length ≠ k.val := fun e => hpk (by
            apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using e)
          simp only [alloc.vec.Vec.length] at h3 ⊢; omega
        have hcount : k.val ≤ provided.length + (presR chunks.val val.val k.val m.val).length := by
          have e1 := congrArg List.length hprov
          simp only [List.length_map] at e1
          have e2 := count_present chunks.val val.val k.val m.val
          have e3 := present_eq chunks.val (k.val + m.val) val.val (by rw [← hnkm, hnv]; exact hsl)
            hnd (fun c hc => by rw [← hnkm, hnv]; exact (hch c hc).2.1)
          simp only [alloc.vec.Vec.length]
          have : chunks.length = chunks.val.length := rfl
          omega
        apply WP.spec_mono (reconstruct_spec hi ci model k m chunks (alloc.vec.Vec.deref val)
          (alloc.vec.Vec.deref provided) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega)
          (by scalar_tac) (by simpa using hok) (by simpa using hpl) (by simpa using hprov))
        rintro rb ⟨hs1, hs2⟩
        obtain ⟨p, hp, hp1⟩ := hs2 hmds' (by simpa using hcount) w hw hwf' (by simpa using hagree)
        obtain ⟨w', -, -, hp1', hkn⟩ := hs1 p hp
        rw [hp1] at hp1'; subst hp1'
        exact ⟨p, hp, hp1, by simpa using hkn⟩
    · rintro rb ⟨p, rfl, hp1, hkn⟩
      obtain ⟨word, known⟩ := p
      simp only [basic.branch_ok, Std.bind_ok, bind_tc_ok] at hp1 hkn ⊢
      have hwl' : word.val.length = k.val + m.val := by rw [hp1]; exact hwf'.1
      apply WP.spec_bind (extract_data_spec hi ci model (alloc.vec.Vec.deref word) k s.len
        (by omega) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega) (by
          have : k.val < n.val := by omega
          have : k.val * s.len.val ≤ n.val * s.len.val := Nat.mul_le_mul_right _ (by omega)
          have : n.val * s.len.val ≤ Usize.max / 2 := by rw [hslen, hnv]; exact hfit
          scalar_tac))
      rintro r1 ⟨-, hr1⟩
      have hd : r1 = .Ok d := by
        rw [hr1 d]
        simp only [basic.deref_val, hp1, hslen, hkv]
        exact henc
      subst hd
      simp only [basic.branch_ok, Std.bind_ok, bind_tc_ok]
      apply WP.spec_bind (verify_commitment_spec hi ci model f hf bd hbd rt hrt root
        (alloc.vec.Vec.deref word) (alloc.vec.Vec.deref known) (by simp [hkn.1, hwl']))
      rintro r2 ⟨-, hr2⟩
      obtain ⟨sd, hsd⟩ : ∃ sd : Slice Digest, sd.val = w.map (hs f) :=
        ⟨Slice.from (w.map (hs f)) (by simp [hwf.1]; scalar_tac), by simp⟩
      have hfill : sd.val = fill (hs f) (alloc.vec.Vec.deref word).val
          (alloc.vec.Vec.deref known).val := by
        rw [hsd]; simp only [basic.deref_val, hp1]
        rw [fill_known (hs f) chunks.val val.val (k.val + m.val) w known.val hkn hdig hwf'.1]
      have hok2 : r2 = .Ok () := (hr2 sd hfill).2 (hroot sd hsd)
      subst hok2
      simp
  · exfalso
    obtain ⟨e, hr⟩ := basic.branch_break cf_post (by assumption)
    subst hr
    have hcol : ¬((∀ c ∈ chunks.val, Fine root s.len.val total.val c) ∧
        (chunks.val.map (fun c => c.index)).Nodup) := (by assumption : _ ∧ _).1
    apply hcol
    refine ⟨fun c hc => ⟨(hch c hc).1, by rw [hslen]; exact hcw c hc, (hch c hc).2.1⟩, hnd⟩
  · exfalso
    have hb : ¬ b2 = true := by assumption
    apply hb; rw [b2_post]
    have hnv : n.val = total.val := by rw [n_post]; scalar_tac
    rw [hslen, hnv]; exact hfit

end

end commonware_verification_coding.formal.complete
