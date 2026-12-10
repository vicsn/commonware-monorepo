module

public import CommonwareMerkle.MultiEntries
public import CommonwareMerkle.Honest
public import CommonwareMerkle.MultiSort

/-! # Rebuilding from the honest nodes

If the proof lists every node of the honest structure with its honest digest, at strictly
ascending positions, `multi_root` rebuilds the honest peaks: `rebuild_multi`, `child` and
`multi_peaks` return the honest digests. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
  (ae : ∀ e, ∃ s, AE.as_ref e = ok s)

/-- The proof's positions and digests are `entries`, at strictly ascending positions. -/
structure Lists (inputs : multi.Multi E D) (entries : List (Std.U64 × D)) : Prop where
  pos : inputs.positions.val = entries.map Prod.fst
  dig : inputs.digests.val = entries.map Prod.snd
  asc : AscFrom inputs.positions.val 0

omit law ae in
/-- On a strictly ascending list, `findN` finds an index of the value it is asked for. -/
theorem findN_complete (l : List Std.U64) (s : Sorted l) (v lo hi i : Nat) (hlo : lo ≤ i)
    (hih : i < hi) (hl : hi ≤ l.length) (hv : (l[i]'(by omega)).val = v) :
    findN l v lo hi = some i := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [findN, dif_pos ⟨by omega, hl⟩]
    have hm : lo + (hi - lo) / 2 < l.length := by omega
    by_cases h2 : (l[lo + (hi - lo) / 2]'hm).val = v
    · simp only [h2, if_true]
      congr 1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := s _ i h (by omega)
        omega
      · have := s i _ h hm
        omega
    · simp only [h2, if_false]
      by_cases h3 : (l[lo + (hi - lo) / 2]'hm).val < v
      · simp only [h3, if_true]
        have hgt : lo + (hi - lo) / 2 < i := by
          by_contra hc
          have := sorted_mono l s (show i ≤ lo + (hi - lo) / 2 by omega) hm
          omega
        exact ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi
          (by omega) hih hl hv rfl
      · simp only [h3, if_false]
        have hlt : i < lo + (hi - lo) / 2 := by
          by_contra hc
          have := sorted_mono l s (show lo + (hi - lo) / 2 ≤ i by omega) (by omega)
          omega
        exact ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2)
          hlo hlt (by omega) hv rfl

omit law ae in
/-- A node listed in `entries` is read back from the proof by its position. -/
theorem witnessN_entry (inputs : multi.Multi E D) (entries : List (Std.U64 × D))
    (h : Lists inputs entries) (p : Std.U64) (d : D) (hm : (p, d) ∈ entries) :
    witnessN inputs p.val = some d := by
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
  have hpl : inputs.positions.val.length = entries.length := by rw [h.pos]; simp
  have hdl : inputs.digests.val.length = entries.length := by rw [h.dig]; simp
  have s := sorted_of_asc _ h.asc
  have hp : (inputs.positions.val[i]'(by omega)) = p := by
    simp only [h.pos, List.getElem_map, hie]
  have hd : (inputs.digests.val[i]'(by omega)) = d := by
    simp only [h.dig, List.getElem_map, hie]
  have hf := findN_complete inputs.positions.val s p.val 0 inputs.positions.length i (by omega)
    (by simp only [Slice.length]; omega) (by simp only [Slice.length]; omega) (by rw [hp])
  unfold witnessN
  rw [hf]
  simp only [Slice.length] at *
  simp [hdl, hi, hd]

/-- The chosen elements are the elements of the structure at the selected locations. -/
structure Chosen (els : List E) (inputs : multi.Multi E D) : Prop where
  len : inputs.locations.length = inputs.elements.length
  asc : AscFrom inputs.locations.val 0
  sel : ∀ j (hj : j < inputs.locations.length) (hc : j < inputs.elements.length),
    elemF ae inputs.elements.val[j] = elemOf ae els inputs.locations.val[j].val

/-- A subtree whose honest digest is listed, and is rebuilt unless it is empty, is picked. -/
theorem pickN_honest (inputs : multi.Multi E D) (q : Std.U64) (empty : Bool)
    (rebuilt : Option D) (sib : Bool) (t : D) (hw : witnessN inputs q.val = some t)
    (hr : empty = false → rebuilt = some t) :
    pickN law inputs q empty rebuilt sib = some t := by
  unfold pickN
  cases empty with
  | true => simp [hw]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [hr rfl]
    cases sib <;> simp [hw]

include law ae in
/-- `rebuildMN` of a subtree that holds the selected elements `lo..hi` is its honest digest. -/
theorem rebuildMN_honest (els : List E) (inputs : multi.Multi E D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ U64.max) (n : Nat) :
    ∀ (p : Std.U64) (f lo hi : Nat), n < 64 → f + 2 ^ n ≤ els.length → lo < hi →
      hi ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → j < hi →
        f ≤ inputs.locations.val[j].val ∧ inputs.locations.val[j].val < f + 2 ^ n) →
      (∀ e ∈ entriesN law (elemOf ae els) p n f, e ∈ entries) →
      rebuildMN law ae inputs p n f lo hi = some (treeN law (elemOf ae els) p n f) := by
  have hlen := hc.len
  have hL : inputs.locations.length = inputs.locations.val.length := rfl
  have hE : inputs.elements.length = inputs.elements.val.length := rfl
  have s := sorted_of_asc _ hc.asc
  induction n with
  | zero =>
    intro p f lo hi hn hf hlh hhi hloc hent
    have h1 : hi - lo = 1 := by
      by_contra hne
      have a := hloc lo (by omega) (le_refl _) hlh
      have b := hloc (lo + 1) (by omega) (by omega) (by omega)
      have := s lo (lo + 1) (by omega) (by omega)
      simp only [pow_zero] at a b
      omega
    rw [rebuildMN, dif_neg (by intro h; rcases h with h | h | h <;> omega)]
    simp only [if_true, h1, ne_eq, not_true_eq_false, if_false]
    have a := hloc lo (by omega) (le_refl _) hlh
    simp only [pow_zero] at a
    have hj := hc.sel lo (by omega) (by omega)
    have e : (inputs.locations.val[lo]'(by omega)).val = f := by omega
    rw [e] at hj
    simp only [treeN, hj]
  | succ n ih =>
    intro p f lo hi hn hf hlh hhi hloc hent
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have bd := splitN_bounds inputs.locations.val lo hi (f + 2 ^ n) (by omega)
    have P := splitN_part inputs.locations.val s lo hi (f + 2 ^ n) (by omega) (by omega)
    have hc1 := entriesN_children law (elemOf ae els) p n f
    have W1 : witnessN inputs (childrenN law p (n + 1)).1.val =
        some (treeN law (elemOf ae els) (childrenN law p (n + 1)).1 n f) :=
      witnessN_entry inputs entries hl _ _
        (hent _ (hc1.1 _ (entriesN_mem_root law (elemOf ae els) _ n f)))
    have W2 : witnessN inputs (childrenN law p (n + 1)).2.val =
        some (treeN law (elemOf ae els) (childrenN law p (n + 1)).2 n (f + 2 ^ n)) :=
      witnessN_entry inputs entries hl _ _
        (hent _ (hc1.2 _ (entriesN_mem_root law (elemOf ae els) _ n (f + 2 ^ n))))
    rw [rebuildMN, dif_neg (by intro h; rcases h with h | h | h <;> omega),
      if_neg (by omega), if_neg (by simp only [Nat.add_sub_cancel]; omega)]
    simp only [Nat.add_sub_cancel]
    generalize hm : splitN inputs.locations.val lo hi (f + 2 ^ n) = m at bd P ⊢
    rw [pickN_honest law inputs _ _ _ _ _ W1 (fun hne => ?_)]
    · rw [pickN_honest law inputs _ _ _ _ _ W2 (fun hne => ?_)]
      · simp only [treeN]
      · have hne' : m < hi := by simpa using hne
        refine ih _ _ _ _ (by omega) (by omega) hne' hhi ?_ ?_
        · intro j hj h1 h2
          have a := P.2 j hj h1 h2
          have b := hloc j hj (by omega) h2
          omega
        · intro e he
          exact hent e (hc1.2 e he)
    · have hne' : lo < m := by simpa using hne
      refine ih _ _ _ _ (by omega) (by omega) hne' (by omega) ?_ ?_
      · intro j hj h1 h2
        have a := P.1 j hj h1 h2
        have b := hloc j hj h1 (by omega)
        omega
      · intro e he
        exact hent e (hc1.1 e he)

end commonware_verification_merkle.formal
