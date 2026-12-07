module

public import CommonwareCoding.Decode

/-! # What a successful decode establishes, and when decode succeeds

Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.decodemain
open collect steps modelspec layout decodespec

/-- The first `k` shards of `w` are `sl` bytes wide and hold the layout of `d` at its canonical
width. -/
def Encodes (w : List Shard) (k sl : Nat) (d : List Std.U8) : Prop :=
  (∀ x ∈ w.take k, x.length = sl) ∧ d.length ≤ 4294967295 ∧ canon d.length k = sl ∧
    4 + d.length ≤ k * sl ∧ flat (w.take k) = layout d k sl

attribute [local step] codeword_fits_spec collect_spec

theorem sv_mem (L : List CS) (slots : List (Option Std.Usize)) (i : Nat) (c : CS)
    (h : sv L slots i = some c) : c ∈ L := by
  unfold sv at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem fill_known (g : Shard → Digest) (L : List CS) (slots : List (Option Std.Usize)) (n : Nat)
    (w : List Shard) (known : List (Option Digest)) (hk : KnownOK L slots n w known)
    (hd : ∀ c ∈ L, c.digest = g c.shard) (hw : w.length = n) :
    fill g w known = w.map g := by
  obtain ⟨hkl, hk⟩ := hk
  apply List.ext_getElem
  · simp [fill, hkl, hw]
  · intro i h1 h2
    simp only [fill, List.getElem_zipWith, List.getElem_map]
    have hi : i < n := by simp [fill] at h1; omega
    cases hki : known[i]'(by omega) with
    | none => simp
    | some d =>
      obtain ⟨c, hc, hcd, hcw⟩ := hk i hi d (by rw [List.getElem?_eq_getElem (by omega), hki])
      simp only [Option.getD_some]
      rw [← hcd, hd c (sv_mem _ _ _ _ hc)]
      rw [List.getElem?_eq_getElem (by omega)] at hcw
      injection hcw with hcw; rw [hcw]

section
variable {H C T P : Type _} (hi : formal.model.Hash H) (ci : formal.model.Commitment C T P)
  (model : formal.model.Model H C)
  (f : Slice Std.U8 → Digest) (hf : ∀ s, hi.hash model.hasher s = ok (f s))
  (bd : Slice Digest → T) (hbd : ∀ s, ci.build model.commitment s = ok (bd s))
  (rt : T → Digest) (hrt : ∀ t, ci.root model.commitment t = ok (rt t))

include hf hbd hrt in
theorem decode_sound (total min : Std.U16) (h0 : 0 < min.val) (h1 : min.val < total.val)
    (root : Digest) (chunks : Slice CS)
    (hdig : ∀ c ∈ chunks.val, c.digest = hs f c.shard) :
    rules.decode (MB hi ci) model total min root chunks ⦃ r => ∀ d, r = .Ok d →
      ∃ w ∈ table model, WF w total.val ∧ ∃ sl : Nat, sl ≤ 4294967295 ∧
        total.val * sl ≤ Usize.max / 2 ∧ Encodes w min.val sl d.val ∧
        ∀ s : Slice Digest, s.val = w.map (hs f) → rt (bd s) = root ⦄ := by
  unfold rules.decode
  simp only [formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.supports,
    max_data_eq]
  step*
  · have hr : r = .Ok val := basic.branch_continue cf_post (by assumption)
    rw [hr] at r_post
    obtain ⟨hfine, hnd, hsl⟩ := r_post
    have hnv : n.val = total.val := by rw [n_post]; scalar_tac
    have hkv : k.val = min.val := by rw [k_post]; scalar_tac
    have hslen : val.length = total.val := hsl.1
    have hslen' : val.val.length = total.val := hsl.1
    have hnkm : n.val = k.val + m.val := by omega
    have hok : ∀ j (hj : j < val.length) p, val.val[j] = some p → p.val < chunks.length := by
      intro j hj p h; obtain ⟨hp, -, -⟩ := (hsl.2 j hj).1 p h; exact hp
    have hfit : n.val * s.len.val ≤ Usize.max / 2 := by rw [← b2_post]; assumption
    have hsmax : s.len.val ≤ 4294967295 := by
      have : ¬ s.len > 4294967295#usize := by assumption
      scalar_tac
    apply WP.spec_bind (decode_loop_spec hi ci chunks k val (alloc.vec.Vec.new _) 0#usize
      (by simp only [alloc.vec.Vec.length] at hslen ⊢; omega) (by simp) hok (by simp [prov]))
    intro provided hprov
    refine WP.spec_bind (Pₘ := fun rb => ∀ p, rb = .Ok p → ∃ w ∈ table model,
      WF w (k.val + m.val) ∧ p.1.val = w ∧ KnownOK chunks.val val.val (k.val + m.val) w p.2.val) ?_ ?_
    · split
      · rename_i hpk
        apply WP.spec_mono (reencode_spec hi ci model k m chunks (alloc.vec.Vec.deref val)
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
          have h2 := prov_length chunks.val val.val k.val
          have h3 : provided.length ≠ k.val := fun e => hpk (by
            apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using e)
          simp only [alloc.vec.Vec.length] at h3 ⊢; omega
        apply WP.spec_mono (reconstruct_spec hi ci model k m chunks (alloc.vec.Vec.deref val)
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
        simp only [basic.branch_ok, Std.bind_ok, bind_tc_ok]
        apply WP.spec_bind (extract_data_spec hi ci model (alloc.vec.Vec.deref word) k s.len
          (by omega) (by simp only [basic.deref_length, alloc.vec.Vec.length]; omega) (by
            have : k.val < n.val := by omega
            have : k.val * s.len.val ≤ n.val * s.len.val := Nat.mul_le_mul_right _ (by omega)
            scalar_tac))
        rintro r1 ⟨-, hr1⟩
        cases r1 with
        | Err e => simp
        | Ok d =>
          have henc := (hr1 d).1 rfl
          simp only [basic.branch_ok, Std.bind_ok, bind_tc_ok]
          apply WP.spec_bind (verify_commitment_spec hi ci model f hf bd hbd rt hrt root
            (alloc.vec.Vec.deref word) (alloc.vec.Vec.deref known) (by simp [hkn.1, hwl]))
          rintro r2 ⟨-, hr2⟩
          cases r2 with
          | Err e => simp
          | Ok u =>
            simp only [basic.branch_ok, Std.bind_ok, bind_tc_ok, WP.spec_ok]
            intro d' hd'
            injection hd' with hd'; subst hd'
            refine ⟨w, hw, by rw [show total.val = k.val + m.val by omega]; exact hwf, s.len.val, hsmax, by rw [← hnv]; exact hfit, ?_, ?_⟩
            · simp only [basic.deref_val, hp1] at henc
              rw [← hkv]; exact henc
            · intro sd hsd
              apply (hr2 sd ?_).1 rfl
              rw [hsd]; simp only [basic.deref_val, hp1]
              rw [fill_known (hs f) chunks.val val.val (k.val + m.val) w known.val hkn hdig hwf.1]

end
end commonware_verification_coding.formal.decodemain
