module

public import CommonwareMerkle.MultiOpen

/-! # Two multi-proofs that select a location with different elements under one root collide -/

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

/-- What a successful `multiListN` checked. -/
theorem multiListN_some (leaves : Std.U64) (inputs : multi.Multi E D) (l : List D)
    (h : multiListN law ae leaves inputs = some l) :
    0 < inputs.locations.length ∧ inputs.locations.length = inputs.elements.length ∧
      Sorted inputs.locations.val ∧
      ∃ peaks, peaksF law leaves = some peaks ∧ peaks.length ≤ 64 ∧
        ValidFrom peaks.val 0 leaves.val ∧ multiPeaksN law ae inputs peaks.val 0 0 = some l := by
  unfold multiListN at h
  by_cases h1 : inputs.locations.length = 0 ∨ inputs.locations.length ≠ inputs.elements.length ∨
      inputs.positions.length ≠ inputs.digests.length ∨ ¬AscFrom inputs.locations.val 0 ∨
      ¬AscFrom inputs.positions.val 0
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    simp only [not_or, not_not] at h1
    obtain ⟨h1, h2, h3, h4, h5⟩ := h1
    refine ⟨by omega, h2, sorted_of_asc _ h4, ?_⟩
    obtain ⟨peaks, hp⟩ : ∃ p, peaksF law leaves = some p := by
      cases e : peaksF law leaves with
      | none => rw [e] at h; cases h
      | some q => exact ⟨q, rfl⟩
    rw [hp] at h
    simp only at h
    by_cases h6 : peaks.length ≤ 64 ∧ ValidFrom peaks.val 0 leaves.val
    · rw [if_pos h6] at h
      exact ⟨peaks, hp, h6.1, h6.2, h⟩
    · rw [if_neg h6] at h; cases h

omit ae in
/-- A peak list that folds has the entries to fold first. -/
theorem foldPeaksN_le (l : List D) (t : Nat) (f : D) (h : foldPeaksN law l t = some f) :
    t ≤ l.length ∧ l ≠ [] := by
  by_cases ne : l = []
  · rw [foldPeaksN, dif_pos ne] at h; cases h
  · rw [foldPeaksN, dif_neg ne] at h
    simp only at h
    by_cases hp : (if t = 0 then 1 else t) > l.length
    · rw [if_pos hp] at h; cases h
    · refine ⟨?_, ne⟩
      split_ifs at hp <;> omega

omit ae in
/-- A list `l` with one entry for each of the `n` peaks, re-cut as a proof of one location in
peak `kk` folds it: the fold is the same, the entry of peak `kk` lies `kk - c` entries after
the leading accumulator, and without it the list is the accumulator, the entries before and
after peak `kk`, and the bag of the rest. -/
theorem recutN_multi (l : List D) (i : Nat) (f : D) (n kk : Nat) (hn : l.length = n)
    (hk : kk < n) (hi : i ≤ n) (hf : foldPeaksN law l i = some f) (c τ : Nat)
    (hc : c = cutN (backwardF law) i kk) (hτ : τ = kk + 1 + afterN (backwardF law) i kk n)
    (acc : D) (hacc : ∀ h : 0 < l.length, 0 < c → some acc = foldFromN law l l[0] 1 c) :
    foldPeaksN law (recutN law l 0 c τ acc) (foldCountN c i) = some f ∧
      (recutN law l 0 c τ acc).length = leadN c + (τ - c) + (if τ < n then 1 else 0) ∧
      (recutN law l 0 c τ acc)[leadN c + (kk - c)]? = l[kk]? ∧
      (recutN law l 0 c τ acc).take (leadN c + (kk - c)) ++
          (recutN law l 0 c τ acc).drop (leadN c + (kk - c) + 1) =
        (if 0 < c then [acc] else []) ++ (l.drop c).take (kk - c) ++
          (l.drop (kk + 1)).take (τ - (kk + 1)) ++
          (if h : τ < l.length then [bagBackN law l τ h] else []) := by
  have hck : c ≤ kk := by rw [hc]; simp only [cutN]; split_ifs <;> omega
  have hkτ : kk < τ := by omega
  have hτn : τ ≤ n := by rw [hτ]; simp only [afterN]; split_ifs <;> omega
  have ne : l ≠ [] := by intro h; rw [h] at hn; simp at hn; omega
  have o0 : offN 0 = 0 := by simp [offN]
  have fits : τ - offN 0 ≤ l.length := by rw [o0]; omega
  have hfold' : foldPeaksN law l (foldCountN 0 i) = some f := by
    simpa [foldCountN] using hf
  have bw' : backwardF law = true → c ≤ i ∧ (τ - offN 0 = l.length ∨ max i 1 ≤ τ) := by
    intro b; rw [hc, hτ]; simp only [cutN, afterN, b, ↓reduceIte, o0]; omega
  have fw' : backwardF law = false → τ - offN 0 = l.length := by
    intro b; rw [hτ]; simp only [afterN, b, ↓reduceIte, Bool.false_eq_true, o0]; omega
  have hlen : (if 0 < c then 1 else 0) + (τ - offN 0 -
      (if 0 < c then c - offN 0 else 0)) + (if τ - offN 0 < l.length then 1 else 0)
      = leadN c + (τ - c) + (if τ < n then 1 else 0) := by
    simp only [leadN, o0, hn]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact recut_fold law _ _ _ _ _ _ _ ne (Nat.zero_le _) (by omega) fits
      (fun h p => by rw [o0]; exact hacc h p) bw' fw' hfold'
  · rw [recutN_length law _ _ _ _ _ (Nat.zero_le _) (by omega) fits, hlen]
  · rw [recutN_at law _ _ _ _ _ _ (Nat.zero_le _) (by omega) fits hck hkτ, o0]; rfl
  · simp only [recutN, o0, Nat.sub_zero]
    have hM : (if 0 < c then c else 0) = c := by split_ifs <;> omega
    rw [hM]
    generalize hA : (if 0 < c then [acc] else []) = A
    have hAl : leadN c = A.length := by rw [← hA]; simp only [leadN]; split_ifs <;> rfl
    generalize (if h : τ < l.length then [bagBackN law l τ h] else []) = T
    have hMl : ((l.drop c).take (τ - c)).length = τ - c := by
      rw [List.length_take, List.length_drop]; omega
    rw [hAl, List.append_assoc A _ T, List.take_length_add_append,
      show A.length + (kk - c) + 1 = A.length + (kk - c + 1) by omega,
      List.drop_length_add_append, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.take_take, List.drop_take, List.drop_drop,
      show min (kk - c) (τ - c) = kk - c by omega,
      show τ - c - (kk - c + 1) = τ - (kk + 1) by omega]
    rw [show c + (kk - c + 1) = kk + 1 by omega]
    simp only [List.append_assoc]

/-- Binding the result of a branch is branching on the binding. -/
theorem bind_ite {α β : Type _} (c : Prop) [Decidable c] (a b : Result α) (k : α → Result β) :
    Std.bind (if c then a else b) k = if c then Std.bind a k else Std.bind b k := by
  split <;> rfl

set_option maxHeartbeats 8000000 in
include law ae in
/-- `single_of_multi` turns a multi-proof that is listed and folded, and that selects a
location, into a single-element proof of that location that `root_digest` accepts with the same
root. -/
theorem single_of_multi.spec (location n : Std.U64) (iv : Std.Usize) (a : multi.Multi E D)
    (la : List D) (f : D) (hla : multiListN law ae n a = some la)
    (hfa : foldPeaksN law la iv.val = some f) (ka : Nat)
    (hka : ∃ h : ka < a.locations.length, (a.locations.val[ka]'h).val = location.val)
    (hea : ka < a.elements.val.length) :
    single_of_multi H AE A nodes location n iv a ⦃ r => ∃ ds, r = some ds ∧
      ds.val.length < Usize.max ∧ location.val < n.val ∧
      Accepts law n iv location (elemF ae (a.elements.val[ka]'hea)) ds.deref
        (commitF law n iv f) ⦄ := by
  obtain ⟨_, alen, asorted, pk, hpk, h64, hv, hma⟩ := multiListN_some law ae _ _ _ hla
  have hla_len := multiPeaksN_length law ae _ _ _ _ _ hma
  obtain ⟨hka1, hka2⟩ := hka
  have hloc : location.val < n.val := by
    have := multiPeaksN_lt law ae _ _ 0 0 _ 0 _ asorted (by simpa using hv) hma ka (Nat.zero_le _)
      hka1
    rw [hka2] at this; exact this
  obtain ⟨kk, hk, hold⟩ := validFrom_cover pk.val 0 _ hv location.val (Nat.zero_le _) hloc
  simp only [vec_length] at h64
  have hiv : iv.val ≤ pk.val.length := by
    have := (foldPeaksN_le law la iv.val f hfa).1
    omega
  obtain ⟨lay, hlay, ltf, lbef, laft, lpos, lhei, lsta⟩ := single_layout_of law n iv location pk
    hpk h64 hv hloc hiv kk hk hold
  have e1 : H.peaks nodes n = ok (some pk) := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (peaks.spec law n)
    rw [hx, hxp, hpk]
  have hnn : ¬ location ≥ n := by scalar_tac
  have hrl : ∀ (b : Bool) (e : Std.U64), b = backwardF law → e.val = location.val + 1 →
      range.range_layout pk.deref iv b location e ⦃ o => ∃ l, o = some l ∧ l.first.val = kk ∧
        l.last.val = kk + 1 ∧ l.folded.val = cutN (backwardF law) iv.val kk ∧
        l.listed_after.val = afterN (backwardF law) iv.val kk pk.deref.length ⦄ := by
    intro b e hb he
    subst hb
    exact range_layout_one pk.deref iv _ location e n (by simpa [deref_val] using hv) he
      (by simpa [Slice.length, deref_val] using hiv) kk
      (by simpa [Slice.length, deref_val] using hk) (by simpa [deref_val] using hold)
  have hck : cutN (backwardF law) iv.val kk ≤ kk := by simp only [cutN]; split_ifs <;> omega
  have hom := open_multi.spec (H := H) (A := A) (nodes := nodes) law ae
  have hdl : pk.deref.length = pk.val.length := by simp [Slice.length, deref_val]
  have haf : kk + 1 + afterN (backwardF law) iv.val kk pk.val.length ≤ pk.val.length := by
    simp only [afterN]; split_ifs <;> omega
  have hus : 200 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hp := hold
  simp only [HoldsLoc] at hp
  unfold single_of_multi
  simp only [e1, hnn, ↓reduceIte, bind_tc_ok, Std.bind_tc_eq, Std.bind_ok, bind_ite,
    Std.bind_assoc]
  step*
  -- The list is the one the proof folds.
  all_goals first
    | (exfalso; rw [‹o = none›, hla] at o_post; cases o_post; done)
    | skip
  all_goals
    have el : list.val = la := by
      rw [‹o = some list›, hla] at o_post; exact Option.some.inj o_post
    subst el
    have hll : list.val.length = pk.val.length := by omega
    have ell : layout = l := Option.some.inj ((o2_post.symm.trans ‹o2 = some layout›).symm)
    subst ell
    have eτ : tail.val = kk + 1 + afterN (backwardF law) iv.val kk pk.val.length := by
      rw [tail_post, o2_post1, o2_post3, hdl]
  -- The list is long enough for the cuts.
  all_goals first
    | (show (0#usize : Std.Usize).val < _
       have hz : (0#usize : Std.Usize).val = 0 := by simp
       rw [hz]; show 0 < list.val.length; omega)
    | (show tail.val ≤ _; simp only [Slice.length, deref_val]; omega)
    | (show tail.val < _; simpa [Slice.length, deref_val] using ‹tail < list.len›)
    | (exfalso
       obtain ⟨a', ha'⟩ := foldFromN_some law list.deref.val _ 1 layout.folded.val t rfl
         (by simp only [deref_val]; omega)
       rw [‹o3 = none›, ha'] at o3_post; cases o3_post; done)
    | skip
  -- The leading accumulator, and the digests before the opening.
  all_goals first
    | (have hacc : ∀ h : 0 < list.val.length, 0 < cutN (backwardF law) iv.val kk →
          some acc = foldFromN law list.val list.val[0] 1 (cutN (backwardF law) iv.val kk) :=
        fun _ _ => by
          rw [← ‹o3 = some acc›, o3_post]; simp only [t_post, o2_post2, deref_val])
    | (obtain ⟨acc, hacc⟩ : ∃ acc : D, ∀ h : 0 < list.val.length,
          0 < cutN (backwardF law) iv.val kk →
          some acc = foldFromN law list.val list.val[0] 1 (cutN (backwardF law) iv.val kk) :=
        ⟨f, fun _ h => absurd h (by
          have hnf : ¬0 < layout.folded.val := by simpa using ‹¬layout.folded > 0#usize›
          rw [← o2_post2]; exact hnf)⟩)
  all_goals
    obtain ⟨hR1, hR2, hR3, hR4⟩ := recutN_multi law list.val iv.val f pk.val.length kk hll hk hiv
      hfa _ _ rfl rfl acc hacc
    first
      | (have hP := out2_post; rw [out1_post] at hP)
      | (have hP := out1_post)
    try rw [out_post] at hP
    try rw [x_post] at hP
    have hnew : (alloc.vec.Vec.new D).val = [] := rfl
    have m1 : min kk (kk + 1 + afterN (backwardF law) iv.val kk pk.val.length) = kk := by omega
    have m2 : max (cutN (backwardF law) iv.val kk) (kk + 1) = kk + 1 := by omega
    simp only [hnew, List.nil_append, deref_val, kk_post, o2_post2, eτ, m1, m2] at hP
    have hPl := congrArg List.length hP
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil] at hPl
    have hg := validFrom_get pk.val 0 _ hv kk hk
  all_goals first
    | (show _ < Usize.max; omega)
    | skip
  all_goals
    have hpeak : peak = pk.val[kk] := by rw [peak_post]; simp only [kk_post]
    subst hpeak
  all_goals first
    | (rw [i2_post]; have := n.hmax; clear * - this hg; scalar_tac; done)
    | (show _ + _ < Usize.max; omega)
    | skip
  -- The proof selects the location in the peak, and rebuilds the peak to its listed digest.
  all_goals
    have ha_len : a.locations.len.val = a.locations.length := rfl
    rw [ha_len] at lo_post hi_post
    have hend : «end».val = pk.val[kk].start.val + 2 ^ pk.val[kk].height.val := by
      rw [end_post, i2_post]
    have shA : SelectsAt a location.val lo.val hi.val ka := by
      refine ⟨?_, ?_, ?_, by simpa [Slice.length] using alen, asorted, by simpa using hka1, hka2⟩
      · rw [lo_post]
        by_contra hc
        have := (splitN_index a.locations.val asorted 0 a.locations.length
          pk.val[kk].start.val ka (Nat.zero_le _) (le_refl _) (Nat.zero_le _) hka1).mp (by omega)
        rw [hka2] at this; omega
      · rw [hi_post, hend]
        exact (splitN_index a.locations.val asorted 0 a.locations.length _ ka
          (Nat.zero_le _) (le_refl _) (Nat.zero_le _) hka1).mpr (by rw [hka2]; omega)
      · rw [hi_post]
        exact (splitN_bounds a.locations.val 0 a.locations.length _ (Nat.zero_le _)).2
    have z0 : splitN a.locations.val 0 a.locations.length 0 = 0 := by
      have bd := splitN_bounds a.locations.val 0 a.locations.length 0 (Nat.zero_le _)
      by_contra hc
      have := (splitN_part a.locations.val asorted 0 a.locations.length 0 (Nat.zero_le _)
        (le_refl _)).1 0 (by omega) (le_refl _) (by omega)
      omega
    have hma' : multiPeaksN law ae a pk.val 0
        (splitN a.locations.val 0 a.locations.length 0) = some list.val := by
      rw [z0]; exact hma
    obtain ⟨dA, gA, rA⟩ := multiPeaksN_get law ae a pk.val 0 0 _ list.val asorted
      (by simpa using hv) hma' kk (Nat.zero_le _) hk
    rw [← lo_post, ← hend, ← hi_post] at rA
    have rA := rA (by have := shA.1; have := shA.2.1; omega)
    simp only [Nat.sub_zero] at gA
    obtain ⟨lp0, hsome, hlp0, hrec0⟩ := openMN_recon law ae a location.val ka hea _ _ _ _ _ dA shA
      hp.2.1 (by omega) rA
    rcases b1_post with ⟨hno, hb⟩ | ⟨lp, hop, hb, hout1, hlp⟩
  all_goals first
    | (exfalso; rw [hsome] at hno; cases hno; done)
    | (exfalso; exact ‹¬b1 = true› hb; done)
    | skip
  all_goals
    obtain rfl : lp0 = lp := by rw [hsome] at hop; exact Option.some.inj hop
    refine ⟨_, rfl, ?_, hloc, ?_⟩
    · rw [hout1, List.length_append, hlp0]; omega
    · refine single_accepts law n iv location lay hlay _ _ pk.val.length kk _ f dA lbef laft ltf
        hck hR1 hR2 (hR3.trans gA) (by rw [lhei, lsta]; exact hp) _ lp0
        (by rw [lhei]; exact hlp0) (by rw [lpos, lhei, lsta]; exact hrec0) _ ?_
      rw [deref_val, hout1, hR4, hP]
      first
        | (have hc0 : 0 < cutN (backwardF law) iv.val kk := by
            rw [← o2_post2]; simpa using ‹layout.folded > 0#usize›)
        | (have hc0 : ¬0 < cutN (backwardF law) iv.val kk := by
            rw [← o2_post2]; simpa using ‹¬layout.folded > 0#usize›)
      first
        | (have htr : kk + 1 + afterN (backwardF law) iv.val kk pk.val.length <
              list.val.length := by rw [← eτ]; simpa using ‹tail < list.len›)
        | (have htr : ¬kk + 1 + afterN (backwardF law) iv.val kk pk.val.length <
              list.val.length := by rw [← eτ]; simpa using ‹¬tail < list.len›)
      simp only [hc0, htr, ↓reduceIte, ↓reduceDIte, List.append_assoc, List.nil_append,
        List.append_nil]

set_option maxHeartbeats 4000000 in
include law ae in
/-- `extract_multi` finds a collision for two multi-proofs that are listed and folded to roots
of the same bytes and select a location with different elements. -/
theorem extract_multi.spec (location na nb : Std.U64) (ia ib : Std.Usize)
    (a b : multi.Multi E D) (la lb : List D) (fa fb : D)
    (hla : multiListN law ae na a = some la) (hlb : multiListN law ae nb b = some lb)
    (hfa : foldPeaksN law la ia.val = some fa) (hfb : foldPeaksN law lb ib.val = some fb)
    (same_root : viewF law (commitF law na ia fa) = viewF law (commitF law nb ib fb))
    (ka kb : Nat)
    (hka : ∃ h : ka < a.locations.length, (a.locations.val[ka]'h).val = location.val)
    (hkb : ∃ h : kb < b.locations.length, (b.locations.val[kb]'h).val = location.val)
    (differ : ∀ h1 h2, elemF ae (a.elements.val[ka]'h1) ≠ elemF ae (b.elements.val[kb]'h2))
    (hea : ka < a.elements.val.length) (heb : kb < b.elements.val.length) :
    extract_multi H AE A nodes location (elemF ae (a.elements.val[ka]'hea))
        (elemF ae (b.elements.val[kb]'heb)) na ia a nb ib b ⦃ r => ∀ h1 h2, ∃ c, r = some c ∧
      Collides law (elemF ae (a.elements.val[ka]'h1)) (elemF ae (b.elements.val[kb]'h2)) c ⦄ := by
  obtain ⟨o, ho, dsa, rfl, rooma, hna, acca⟩ := spec_exists (single_of_multi.spec law ae location
    na ia a la fa hla hfa ka hka hea)
  obtain ⟨o1, ho1, dsb, rfl, roomb, hnb, accb⟩ := spec_exists (single_of_multi.spec law ae
    location nb ib b lb fb hlb hfb kb hkb heb)
  unfold extract_multi
  simp only [ho, ho1, bind_tc_ok, Std.bind_tc_eq, Std.bind_ok]
  apply Std.WP.spec_mono (extract_root.spec law location _ na ia dsa.deref location _ nb ib
    dsb.deref (by simpa [Slice.length, deref_val] using rooma)
    (by simpa [Slice.length, deref_val] using roomb))
  intro r hr _ _
  exact hr (Or.inl ⟨differ hea heb, rfl⟩) _ _ hna acca hnb accb same_root

end commonware_verification_merkle.formal
