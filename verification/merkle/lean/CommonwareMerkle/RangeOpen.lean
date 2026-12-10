module

public import CommonwareMerkle.Range

/-! # Opening a range proof at a location it holds -/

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

/-- `open_range` as a pure function: the digests `rebuildN` gives the subtrees off the path from
the subtree at `p` with `2 ^ n` leaves from location `f` to the leaf at `loc`, in the order
`reconN` reads them, and the index of the first unread sibling. -/
noncomputable def openN (s e : Nat) (els : List E) (sibs : List D) (loc : Nat) :
    Std.U64 → Nat → Nat → Nat → Option (List D × Nat)
  | _, 0, _, c => some ([], c)
  | p, n + 1, f, c =>
    if 64 ≤ n + 1 ∨ U64.max - f < 2 ^ n then none
    else if loc - f < 2 ^ n then
      match openN s e els sibs loc (childrenN law p (n + 1)).1 n f c with
      | none => none
      | some (l, c1) =>
        match rebuildN law ae s e els sibs (childrenN law p (n + 1)).2 n (f + 2 ^ n) c1 with
        | none => none
        | some (d, c2) => some (l ++ [d], c2)
    else
      match rebuildN law ae s e els sibs (childrenN law p (n + 1)).1 n f c with
      | none => none
      | some (d, c1) =>
        match openN s e els sibs loc (childrenN law p (n + 1)).2 n (f + 2 ^ n) c1 with
        | none => none
        | some (l, c2) => some (d :: l, c2)

/-- Where `rebuildN` rebuilds a subtree that holds a location the proof opens, `openN` reads
the same siblings and gives an opening from which `reconN` computes the same digest for the
element at the location. -/
theorem openN_recon (s e : Nat) (els : List E) (sibs : List D) (loc : Nat) (hs : s ≤ loc)
    (he : loc < e) (hl : loc - s < els.length) :
    ∀ (n : Nat) (p : Std.U64) (f c : Nat) (d : D) (c' : Nat), f ≤ loc → loc < f + 2 ^ n →
      rebuildN law ae s e els sibs p n f c = some (d, c') →
      ∃ l, openN law ae s e els sibs loc p n f c = some (l, c') ∧ l.length = n ∧
        ∀ pre post, reconN law (elemF ae els[loc - s]) (pre ++ l ++ post) p n (loc - f)
          pre.length = some (d, pre.length + n) := by
  intro n
  induction n with
  | zero =>
    intro p f c d c' hf hlt h
    have hfl : f = loc := by simp at hlt; omega
    subst hfl
    rw [rebuildN_cover law ae _ _ _ _ _ _ _ _ f (by omega) hs he (le_refl _) (by simp)] at h
    rw [if_pos rfl, dif_pos hl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [openN], rfl, fun pre post => by simp [reconN]⟩
  | succ n ih =>
    intro p f c d c' hf hlt h
    have h64 : n + 1 < 64 := by
      by_contra hh
      rw [rebuildN, if_pos (by omega)] at h
      cases h
    rw [rebuildN_cover law ae _ _ _ _ _ _ _ _ loc h64 hs he hf hlt] at h
    rw [if_neg (Nat.succ_ne_zero n)] at h
    simp only [Nat.add_sub_cancel] at h
    by_cases hmax : U64.max - f < 2 ^ n
    · rw [if_pos hmax] at h; cases h
    rw [if_neg hmax] at h
    split at h
    · cases h
    rename_i dl c1 hleft
    split at h
    · cases h
    rename_i dr c2 hright
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases hlr : loc - f < 2 ^ n
    · obtain ⟨l, hop, hlen, hrec⟩ := ih _ f c dl c1 hf (by omega) hleft
      refine ⟨l ++ [dr], ?_, by simp [hlen], fun pre post => ?_⟩
      · rw [openN, if_neg (by omega), if_pos hlr, hop]
        simp only [hright]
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
    · obtain ⟨l, hop, hlen, hrec⟩ := ih _ (f + 2 ^ n) c1 dr c2 (by omega) (by omega) hright
      refine ⟨dl :: l, ?_, by simp [hlen], fun pre post => ?_⟩
      · rw [openN, if_neg (by omega), if_neg hlr]
        simp only [hleft, hop]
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

/-- What `open_range` returns for a subtree that `rebuildN` rebuilds and that holds a location the
proof opens: an opening from which `reconN` computes the same digest, read in full. -/
theorem openN_opened (s e : Nat) (els : List E) (sibs : List D) (loc : Nat) (hs : s ≤ loc)
    (he : loc < e) (hl : loc - s < els.length) (p : Std.U64) (n f c : Nat) (d : D) (c' : Nat)
    (hf : f ≤ loc) (hlt : loc < f + 2 ^ n)
    (hr : rebuildN law ae s e els sibs p n f c = some (d, c'))
    (o : Option Std.Usize) (out path : List D) (hout : out = [])
    (post : (openN law ae s e els sibs loc p n f c = none ∧ o = none) ∨
      ∃ l, ∃ cu : Std.Usize, openN law ae s e els sibs loc p n f c = some (l, cu.val) ∧
        o = some cu ∧ path = out ++ l ∧ l.length = n) :
    o ≠ none ∧
      reconN law (elemF ae els[loc - s]) path p n (loc - f) 0 = some (d, path.length) := by
  obtain ⟨l, hop, hlen, hrec⟩ := openN_recon law ae s e els sibs loc hs he hl n p f c d c' hf hlt hr
  rcases post with ⟨h, -⟩ | ⟨l', cu, h, ho, hp, -⟩
  · rw [hop] at h; cases h
  · rw [hop] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    subst hout hp
    refine ⟨by simp [ho], ?_⟩
    have := hrec [] []
    simpa [hlen] using this

set_option maxHeartbeats 4000000 in
include law ae in
/-- `open_range` computes `openN` and appends its digests to `out`. -/
@[step] theorem open_range.spec (pos : Std.U64) (height : Std.U32) (first location : Std.U64)
    (inputs : range.Inputs E D) (cursor : Std.Usize) (out : alloc.vec.Vec D)
    (room : out.val.length + height.val < Usize.max) :
    open_range H AE nodes pos height first location inputs cursor out ⦃ r =>
      (openN law ae inputs.start.val inputs.end.val inputs.elements.val inputs.siblings.val
          location.val pos height.val first.val cursor.val = none ∧ r.1 = none) ∨
      ∃ l c, openN law ae inputs.start.val inputs.end.val inputs.elements.val inputs.siblings.val
          location.val pos height.val first.val cursor.val = some (l, c.val) ∧ r.1 = some c ∧
        r.2.val = out.val ++ l ∧ l.length = height.val ⦄ := by
  unfold open_range
  step*
  all_goals try rcases p with ⟨dg, cu⟩
  all_goals try subst ‹r = _›
  all_goals try simp only [okOf] at r_post
  all_goals try (have hr := r_post.symm; clear r_post)
  all_goals try simp only
  all_goals try step*
  all_goals first
    | (subst ‹height = 0#u32›; right; exact ⟨[], cursor, by simp [openN], rfl, by simp, by simp⟩)
    | (obtain ⟨n, hn⟩ : ∃ n, height.val = n + 1 := ⟨height.val - 1, by scalar_tac⟩
       have h64 : 64 ≤ n + 1 := by scalar_tac
       left
       rw [hn, openN, if_pos (Or.inl h64)]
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
    rw [hh, openN, hc]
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
  all_goals try simp only [← i3_post]
  all_goals try simp only [← i2_post]
  -- The path goes left.
  all_goals try (
    rcases o_post with ⟨ho, hn⟩ | ⟨l, c, ho, hs, ho1, hlen⟩
    · first
        | exact absurd (hn.symm.trans ‹o = some cursor1›) (by simp)
        | (rw [ho]; simp; done)
    · rw [ho]
      simp only
      first
        | exact absurd (hs.symm.trans ‹o = none›) (by simp)
        | (obtain rfl : c = cursor1 := Option.some.inj (hs.symm.trans ‹o = some cursor1›)
           rw [hr]
           first
             | (simp; done)
             | exact Or.inr ⟨l ++ [dg], cu, rfl, rfl, by simp [out2_post, ho1], by simp [hlen]⟩))
  -- The path goes right.
  all_goals rw [hr]
  all_goals first
    | (simp; done)
    | skip
  all_goals
    simp only
    rcases r_post with ⟨ho, hn⟩ | ⟨l, c, ho, hs, ho1, hlen⟩
    · rw [ho]; exact Or.inl ⟨rfl, hn⟩
    · rw [ho]; exact Or.inr ⟨dg :: l, c, rfl, hs, by simp [ho1, out1_post], by simp [hlen]⟩
termination_by height.val
decreasing_by all_goals scalar_decr_tac

end commonware_verification_merkle.formal
