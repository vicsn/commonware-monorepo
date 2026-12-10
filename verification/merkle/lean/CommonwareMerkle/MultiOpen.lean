module

public import CommonwareMerkle.MultiPeaks

/-! # Opening a multi-proof at a location it selects

`open_multi` collects the digests `childMN` gives the subtrees off the path to the location, and
where `rebuildMN` rebuilds the subtree, `reconN` computes the same digest from them.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

open environment.extract

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
  (ae : ∀ e, ∃ s, AE.as_ref e = ok s)

/-- A node that `rebuildMN` rebuilds from its two children, split at `mid`. -/
theorem rebuildMN_node (inputs : multi.Multi E D) (p : Std.U64) (n f lo hi mid : Nat)
    (h1 : n < 64) (h2 : lo < hi) (h3 : hi ≤ inputs.elements.length) (h4 : n ≠ 0)
    (h5 : 2 ^ (n - 1) ≤ U64.max - f)
    (hmid : splitN inputs.locations.val lo hi (f + 2 ^ (n - 1)) = mid) :
    rebuildMN law ae inputs p n f lo hi =
      match pickN law inputs (childrenN law p n).1 (decide (mid ≤ lo))
          (rebuildMN law ae inputs (childrenN law p n).1 (n - 1) f lo mid) (decide (mid < hi)) with
      | none => none
      | some l =>
        match pickN law inputs (childrenN law p n).2 (decide (hi ≤ mid))
            (rebuildMN law ae inputs (childrenN law p n).2 (n - 1) (f + 2 ^ (n - 1)) mid hi)
            (decide (lo < mid)) with
        | none => none
        | some r => some (nodeF law p l r) := by
  rw [rebuildMN, dif_neg (by simp only [Slice.length] at *; omega), if_neg h4,
    if_neg (by omega), hmid]
  rfl

/-- A multi-proof selects `location` at index `k` of `lo..hi`. -/
def SelectsAt (inputs : multi.Multi E D) (location : Nat) (lo hi k : Nat) : Prop :=
  lo ≤ k ∧ k < hi ∧ hi ≤ inputs.locations.length ∧
    inputs.locations.length = inputs.elements.length ∧ Sorted inputs.locations.val ∧
    ∃ h : k < inputs.locations.length, (inputs.locations.val[k]'h).val = location

/-- `open_multi` as a pure function: the digests `childMN` gives the subtrees off the path from
the subtree at `p` with `2 ^ n` leaves from location `f` and the selected elements `lo..hi` to the
leaf at `loc`, in the order `reconN` reads them. -/
noncomputable def openMN (inputs : multi.Multi E D) (loc : Nat) :
    Std.U64 → Nat → Nat → Nat → Nat → Option (List D)
  | _, 0, _, _, _ => some []
  | p, n + 1, f, lo, hi =>
    if 64 ≤ n + 1 ∨ U64.max - f < 2 ^ n then none
    else if loc - f < 2 ^ n then
      match openMN inputs loc (childrenN law p (n + 1)).1 n f lo
          (splitN inputs.locations.val lo hi (f + 2 ^ n)) with
      | none => none
      | some l =>
        match childMN law ae inputs (childrenN law p (n + 1)).2 n (f + 2 ^ n)
            (splitN inputs.locations.val lo hi (f + 2 ^ n)) hi
            (decide (lo < splitN inputs.locations.val lo hi (f + 2 ^ n))) with
        | none => none
        | some d => some (l ++ [d])
    else
      match childMN law ae inputs (childrenN law p (n + 1)).1 n f lo
          (splitN inputs.locations.val lo hi (f + 2 ^ n))
          (decide (splitN inputs.locations.val lo hi (f + 2 ^ n) < hi)) with
      | none => none
      | some d =>
        match openMN inputs loc (childrenN law p (n + 1)).2 n (f + 2 ^ n)
            (splitN inputs.locations.val lo hi (f + 2 ^ n)) hi with
        | none => none
        | some l => some (d :: l)

/-- Where `rebuildMN` rebuilds a subtree that holds a location the proof selects, `openMN` gives
an opening from which `reconN` computes the same digest for the element selected there. -/
theorem openMN_recon (inputs : multi.Multi E D) (loc k : Nat) (hk : k < inputs.elements.val.length) :
    ∀ (n : Nat) (p : Std.U64) (f lo hi : Nat) (d : D), SelectsAt inputs loc lo hi k →
      f ≤ loc → loc < f + 2 ^ n →
      rebuildMN law ae inputs p n f lo hi = some d →
      ∃ l, openMN law ae inputs loc p n f lo hi = some l ∧ l.length = n ∧
        ∀ pre post, reconN law (elemF ae inputs.elements.val[k]) (pre ++ l ++ post) p n (loc - f)
          pre.length = some (d, pre.length + n) := by
  intro n
  induction n with
  | zero =>
    intro p f lo hi d sel hf hlt h
    obtain ⟨s1, s2, s3, s4, sorted, skh, ske⟩ := sel
    simp only [Slice.length] at s3 s4 skh
    have hnone : ¬(64 ≤ 0 ∨ hi ≤ lo ∨ inputs.elements.length < hi) := by
      simp only [Slice.length]; omega
    rw [rebuildMN, dif_neg hnone, if_pos rfl] at h
    by_cases h1 : hi - lo ≠ 1
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    obtain rfl : k = lo := by omega
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨[], by simp [openMN], rfl, fun pre post => by simp [reconN]⟩
  | succ n ih =>
    intro p f lo hi d sel hf hlt h
    obtain ⟨s1, s2, s3', s4', sorted, hex⟩ := id sel
    obtain ⟨skh, ske⟩ := id hex
    have s3 := s3'
    have s4 := s4'
    simp only [Slice.length] at s3 s4 skh
    have h64 : n + 1 < 64 := by
      by_contra hh
      rw [rebuildMN, dif_pos (Or.inl (by omega))] at h
      cases h
    have hmax : ¬U64.max - f < 2 ^ n := by
      intro hh
      rw [rebuildMN, dif_neg (by simp only [Slice.length]; omega), if_neg (Nat.succ_ne_zero n),
        if_pos (by simpa using hh)] at h
      cases h
    rw [rebuildMN_node law ae inputs p _ _ _ _ _ h64 (by omega)
      (by simp only [Slice.length]; omega) (Nat.succ_ne_zero n) (by simp only [Nat.add_sub_cancel]; omega)
      rfl] at h
    simp only [Nat.add_sub_cancel] at h
    generalize hmid : splitN inputs.locations.val lo hi (f + 2 ^ n) = mid at h
    have hb := splitN_bounds inputs.locations.val lo hi (f + 2 ^ n) (by omega)
    rw [hmid] at hb
    split at h
    · cases h
    rename_i dl hleft
    split at h
    · cases h
    rename_i dr hright
    simp only [Option.some.injEq] at h
    subst h
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hidx := splitN_index inputs.locations.val sorted lo hi (f + 2 ^ n) k (by omega) s3 s1 s2
    rw [hmid, ske] at hidx
    by_cases hlr : loc - f < 2 ^ n
    · have hkm : k < mid := hidx.mpr (by omega)
      have dA : decide (mid ≤ lo) = false := by simp; omega
      rw [dA] at hleft
      have hl' := pickN_false_some law inputs _ _ _ _ hleft
      obtain ⟨l, hop, hlen, hrec⟩ := ih _ f lo mid dl
        ⟨s1, hkm, by simp only [Slice.length]; omega, s4', sorted, hex⟩ hf (by omega) hl'
      refine ⟨l ++ [dr], ?_, by simp [hlen], fun pre post => ?_⟩
      · rw [openMN, if_neg (by omega), if_pos hlr, hmid, hop]
        simp only [childMN, hright]
      · rw [reconN, if_pos hlr]
        have h1 := hrec pre ([dr] ++ post)
        have e1 : pre ++ (l ++ [dr]) ++ post = pre ++ l ++ ([dr] ++ post) := by simp
        rw [e1, h1]
        simp only
        have hlt2 : pre.length + n < (pre ++ l ++ ([dr] ++ post)).length := by simp; omega
        rw [dif_pos hlt2]
        have : (pre ++ l ++ ([dr] ++ post))[pre.length + n] = dr := by
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        rw [this]
        rfl
    · have hkm : mid ≤ k := by
        by_contra hc
        have := hidx.mp (by omega)
        omega
      have dB : decide (hi ≤ mid) = false := by simp; omega
      rw [dB] at hright
      have hr' := pickN_false_some law inputs _ _ _ _ hright
      obtain ⟨l, hop, hlen, hrec⟩ := ih _ (f + 2 ^ n) mid hi dr
        ⟨hkm, s2, s3', s4', sorted, hex⟩ (by omega)
        (by omega) hr'
      refine ⟨dl :: l, ?_, by simp [hlen], fun pre post => ?_⟩
      · rw [openMN, if_neg (by omega), if_neg hlr, hmid]
        simp only [childMN, hleft, hop]
      · rw [reconN, if_neg hlr]
        have hlt2 : pre.length < (pre ++ dl :: l ++ post).length := by simp
        rw [dif_pos hlt2]
        have h1 := hrec (pre ++ [dl]) post
        have e1 : pre ++ [dl] ++ l ++ post = pre ++ dl :: l ++ post := by simp
        have e2 : loc - (f + 2 ^ n) = loc - f - 2 ^ n := by omega
        rw [e1, e2] at h1
        simp only [List.length_append, List.length_cons, List.length_nil] at h1
        rw [h1]
        have : (pre ++ dl :: l ++ post)[pre.length] = dl := by simp
        simp only [this]
        congr 2
        omega

/-- What `open_multi` returns for a subtree that `rebuildMN` rebuilds and that holds a location
the proof selects: an opening from which `reconN` computes the same digest, read in full. -/
theorem openMN_opened (inputs : multi.Multi E D) (loc k : Nat)
    (hk : k < inputs.elements.val.length) (p : Std.U64) (n f lo hi : Nat) (d : D)
    (sel : SelectsAt inputs loc lo hi k) (hf : f ≤ loc) (hlt : loc < f + 2 ^ n)
    (hr : rebuildMN law ae inputs p n f lo hi = some d)
    (o : Bool) (out path : List D) (hout : out = [])
    (post : (openMN law ae inputs loc p n f lo hi = none ∧ o = false) ∨
      ∃ l, openMN law ae inputs loc p n f lo hi = some l ∧ o = true ∧ path = out ++ l ∧
        l.length = n) :
    o = true ∧
      reconN law (elemF ae inputs.elements.val[k]) path p n (loc - f) 0 = some (d, path.length) := by
  obtain ⟨l, hop, hlen, hrec⟩ := openMN_recon law ae inputs loc k hk n p f lo hi d sel hf hlt hr
  rcases post with ⟨h, -⟩ | ⟨l', h, ho, hp, -⟩
  · rw [hop] at h; cases h
  · rw [hop] at h
    simp only [Option.some.injEq] at h
    subst h hout hp
    refine ⟨ho, ?_⟩
    have := hrec [] []
    simpa [hlen] using this

set_option maxHeartbeats 4000000 in
include law ae in
/-- `open_multi` computes `openMN` and appends its digests to `out`. -/
theorem open_multi.spec (pos : Std.U64) (height : Std.U32) (first location : Std.U64)
    (inputs : multi.Multi E D) (lo hi : Std.Usize) (out : alloc.vec.Vec D)
    (room : out.val.length + height.val < Usize.max) :
    open_multi H AE A nodes pos height first location inputs lo hi out ⦃ r =>
      (openMN law ae inputs location.val pos height.val first.val lo.val hi.val = none ∧
        r.1 = false) ∨
      ∃ l, openMN law ae inputs location.val pos height.val first.val lo.val hi.val = some l ∧
        r.1 = true ∧ r.2.val = out.val ++ l ∧ l.length = height.val ⦄ := by
  unfold open_multi
  step*
  all_goals first
    | (subst ‹height = 0#u32›; simp [openMN]; done)
    | (obtain ⟨n, hn⟩ : ∃ n, height.val = n + 1 := ⟨height.val - 1, by scalar_tac⟩
       have h64 : 64 ≤ n + 1 := by scalar_tac
       left
       rw [hn, openMN, if_pos (Or.inl h64)]
       done)
    | skip
  all_goals first
    | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac; done)
    | skip
  all_goals
    have hh : height.val = i.val + 1 := by scalar_tac
    clear i_post
    have hc : childrenN law pos (i.val + 1) = (left, right) := by
      rw [← hh, childrenN_eq, left_post]
    rw [hh, openMN, hc]
    simp only
  all_goals first
    | (have hg : 64 ≤ i.val + 1 ∨ U64.max - first.val < 2 ^ i.val := by
         right; rw [← half_post]; rw [u64_rmax] at i1_post i1_post1; scalar_tac
       rw [if_pos hg]
       exact Or.inl (by simp))
    | (have hg : ¬(64 ≤ i.val + 1 ∨ U64.max - first.val < 2 ^ i.val) := by
         rw [← half_post]; rw [u64_rmax] at i1_post i1_post1; scalar_tac
       rw [if_neg hg])
  all_goals have hpos : 0 < half.val := by rw [half_post]; exact Nat.two_pow_pos _
  all_goals first
    | (have hd : location.val - first.val < 2 ^ i.val := by rw [← half_post]; scalar_tac
       rw [if_pos hd])
    | (have hd : ¬location.val - first.val < 2 ^ i.val := by rw [← half_post]; scalar_tac
       rw [if_neg hd])
  all_goals simp only [← half_post]
  all_goals simp only [← i2_post]
  all_goals simp only [← mid_post]
  -- The path goes left.
  all_goals try (
    rcases b_post with ⟨ho, hb⟩ | ⟨l, ho, hb, ho1, hlen⟩
    · first
        | (rw [ho]; simp; done)
        | exact absurd ‹b = true› (by rw [hb]; simp)
    · rw [ho]
      simp only
      first
        | exact absurd hb ‹¬b = true›
        | (have hch : childMN law ae inputs right i.val i2.val mid.val hi.val
               (decide (lo.val < mid.val)) = o := by rw [o_post]; rfl
           rw [hch, ‹o = none›]; simp; done)
        | (have hch : childMN law ae inputs right i.val i2.val mid.val hi.val
               (decide (lo.val < mid.val)) = o := by rw [o_post]; rfl
           rw [hch, ‹o = some digest›]; simp [out2_post, ho1, hlen]; done))
  -- The path goes right.
  all_goals
    have hch : childMN law ae inputs left i.val first.val lo.val mid.val
        (decide (mid.val < hi.val)) = o := by rw [o_post]; rfl
    rw [hch]
    first
      | (rw [‹o = none›]; simp; done)
      | (rw [‹o = some digest›]
         simp only
         rcases r_post with ⟨ho, hn⟩ | ⟨l, ho, hs, ho1, hlen⟩
         · rw [ho]; exact Or.inl ⟨rfl, hn⟩
         · rw [ho]; exact Or.inr ⟨digest :: l, rfl, hs, by simp [ho1, out1_post], by simp [hlen]⟩)
termination_by height.val
decreasing_by all_goals scalar_decr_tac

end commonware_verification_merkle.formal
