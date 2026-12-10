module

public import CommonwareMerkle.RangeOpen

/-! # Where the peaks lie

Facts about valid peak lists, and where `range_layout` puts the peak that holds a location. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

open environment.extract

/-- The peak holds location `l`. -/
def HoldsLoc (p : element.Peak) (l : Nat) : Prop :=
  p.height.val < 64 ∧ p.start.val ≤ l ∧ l - p.start.val < 2 ^ p.height.val

theorem validFrom_le : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n → x ≤ n
  | [], x, n, h => by simp only [ValidFrom] at h; omega
  | p :: ps, x, n, h => by
    simp only [ValidFrom] at h
    have := validFrom_le ps _ n h.2.2.2
    have := Nat.two_pow_pos p.height.val
    omega

/-- Each peak of a valid list lies between `x` and `n`. -/
theorem validFrom_get : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ j (h : j < ps.length), x ≤ ps[j].start.val ∧ ps[j].height.val < 64 ∧
      ps[j].start.val + 2 ^ ps[j].height.val ≤ n
  | [], _, _, _, j, h => by simp at h
  | p :: ps, x, n, h, j, hj => by
    simp only [ValidFrom] at h
    cases j with
    | zero =>
      have := validFrom_le ps _ n h.2.2.2
      simp only [List.getElem_cons_zero]
      omega
    | succ j =>
      have := validFrom_get ps _ n h.2.2.2 j (by simpa using hj)
      have := Nat.two_pow_pos p.height.val
      simp only [List.getElem_cons_succ]
      omega

/-- A later peak of a valid list starts after an earlier one ends. -/
theorem validFrom_mono : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ j k (hj : j < ps.length) (hk : k < ps.length), j < k →
      ps[j].start.val + 2 ^ ps[j].height.val ≤ ps[k].start.val
  | [], _, _, _, j, k, hj, _, _ => by simp at hj
  | p :: ps, x, n, h, j, k, hj, hk, hjk => by
    simp only [ValidFrom] at h
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero =>
        have := validFrom_get ps _ n h.2.2.2 k (by simpa using hk)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact validFrom_mono ps _ n h.2.2.2 j k _ _ (by omega)

/-- Some peak of a valid list holds each location from `x` to `n`. -/
theorem validFrom_cover : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ l, x ≤ l → l < n → ∃ j, ∃ h : j < ps.length, HoldsLoc ps[j] l
  | [], x, n, h, l, h1, h2 => by simp only [ValidFrom] at h; omega
  | p :: ps, x, n, h, l, h1, h2 => by
    simp only [ValidFrom] at h
    by_cases hl : l < x + 2 ^ p.height.val
    · exact ⟨0, by simp, by simp only [List.getElem_cons_zero, HoldsLoc]; omega⟩
    · obtain ⟨j, hj, hh⟩ := validFrom_cover ps _ n h.2.2.2 l (by omega) h2
      exact ⟨j + 1, by simpa using hj, by simpa using hh⟩

/-- Only one peak of a valid list holds a location. -/
theorem validFrom_unique (ps : List element.Peak) (x n : Nat) (v : ValidFrom ps x n)
    (l j k : Nat) (hj : j < ps.length) (hk : k < ps.length)
    (a : HoldsLoc ps[j] l) (b : HoldsLoc ps[k] l) : j = k := by
  simp only [HoldsLoc] at a b
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := validFrom_mono ps x n v j k hj hk h; omega
  · exact h
  · have := validFrom_mono ps x n v k j hk hj h; omega

/-- Over valid peaks, exactly one peak overlaps a range of one location: the first that does
not end before it. -/
theorem one_overlap (peaks : List element.Peak) (n s : Nat) (v : ValidFrom peaks 0 n)
    (first last : Nat) (hfl : first < last) (hl : last ≤ peaks.length)
    (hne : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s)
    (hmid : ∀ j (h : j < peaks.length), first ≤ j → j < last → peaks[j].start.val < s + 1) :
    last = first + 1 ∧
      ∃ h : first < peaks.length, peaks[first].height.val < 64 ∧ peaks[first].start.val ≤ s ∧
        s - peaks[first].start.val < 2 ^ peaks[first].height.val ∧
        peaks[first].start.val + 2 ^ peaks[first].height.val ≤ U64.max := by
  have hmax : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
      ∀ j (h : j < ps.length), ps[j].start.val + 2 ^ ps[j].height.val ≤ U64.max := by
    intro ps
    induction ps with
    | nil => intro x n _ j h; simp at h
    | cons p ps ih =>
      intro x n hv j hj
      simp only [ValidFrom] at hv
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih _ n hv.2.2.2 j (by simpa using hj)
  have hf : first < peaks.length := by omega
  have hnf := hne hf
  have hmf := hmid first hf (Nat.le_refl _) hfl
  have hg := validFrom_get peaks 0 n v first hf
  have hx := hmax peaks 0 n v first hf
  have hh := hg.2.1
  have hlt : s - peaks[first].start.val < 2 ^ peaks[first].height.val := by
    by_contra hc
    exact hnf ⟨hh, by omega, by omega⟩
  have hl1 : last = first + 1 := by
    by_contra hc
    have hf1 : first + 1 < peaks.length := by omega
    have hm1 := hmid (first + 1) hf1 (by omega) (by omega)
    have hmono := validFrom_mono peaks 0 n v first (first + 1) hf hf1 (by omega)
    omega
  exact ⟨hl1, hf, hh, by omega, hlt, hx⟩

/-- Among valid peaks, `range_layout` of the locations from `location` to the leaf count puts
the peak that holds `location` first. -/
theorem range_layout_holds (peaks : Slice element.Peak) (location n : Std.U64)
    (hv : ValidFrom peaks.val 0 n.val) (kk : Nat) (hk : kk < peaks.length)
    (hold : HoldsLoc peaks.val[kk] location.val) :
    range.range_layout peaks 0#usize false location n ⦃ o =>
      ∃ l, o = some l ∧ l.first.val = kk ⦄ := by
  have gk := validFrom_get peaks.val 0 n.val hv kk hk
  have hlen : peaks.length = peaks.val.length := rfl
  unfold range.range_layout
  step*
  all_goals
    have hf : first.val = kk := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with lt | gt
      · have m := validFrom_mono peaks.val 0 n.val hv first.val kk (by omega) hk lt
        have g := validFrom_get peaks.val 0 n.val hv first.val (by omega)
        have := Nat.two_pow_pos (peaks.val[first.val]'(by omega)).height.val
        simp only [HoldsLoc] at hold
        exact first_post3 (by omega) ⟨g.2.1, by omega, by omega⟩
      · have h2 := first_post2 kk hk (Nat.zero_le _) gt
        simp only [HoldsLoc, EndsBefore] at h2 hold
        omega
  · exfalso
    have h0 : last.val = kk := by rw [← hf, ‹first = last›]
    have h3 := last_post3 (by omega)
    simp only [h0] at h3
    have := Nat.two_pow_pos peaks.val[kk].height.val
    omega
  · exact ⟨_, rfl, hf⟩

end commonware_verification_merkle.formal
