module

public import CommonwareMerkle.RangeSide
public import CommonwareMerkle.Pair

/-! # The single-element proof that a range proof holds

What `single_of_range` is made of: the layout of one location among valid peaks, a list without
one entry, and the opening that `root_digest` accepts with the fold of the range proof. -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

open environment.extract

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- The loop of `push_without` appends `list[i..e]` without the entry at `k`. -/
@[step] theorem push_without_loop.spec (list : Slice D) (i e k : Std.Usize)
    (out : alloc.vec.Vec D) (le : e.val ≤ list.length) (fits : out.val.length ≤ i.val) :
    push_without_loop list i e k out ⦃ r => r.val = out.val ++
      (list.val.drop i.val).take (min k.val e.val - i.val) ++
      (list.val.drop (max i.val (k.val + 1))).take (e.val - max i.val (k.val + 1)) ⦄ := by
  unfold push_without_loop
  step*
  · split
    · have hik : i.val ≠ k.val := by
        intro h
        exact (by simpa using ‹(i != k) = true› : ¬i = k) (UScalar.eq_of_val_eq h)
      step*
      · rw [out1_post, List.length_append, i1_post]; simp only [List.length_cons, List.length_nil]
        omega
      have lt : i.val < list.val.length := by scalar_tac
      have hie : i.val < e.val := by scalar_tac
      rw [r_post, out1_post, i1_post, x_post]
      rcases Nat.lt_or_gt_of_ne hik with h | h
      · rw [show min k.val e.val - i.val = (min k.val e.val - (i.val + 1)) + 1 by omega,
          show max (i.val + 1) (k.val + 1) = k.val + 1 by omega,
          show max i.val (k.val + 1) = k.val + 1 by omega, List.drop_eq_getElem_cons lt]
        simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append,
          List.nil_append, List.append_nil]
      · rw [show min k.val e.val - i.val = 0 by omega,
          show min k.val e.val - (i.val + 1) = 0 by omega,
          show max (i.val + 1) (k.val + 1) = i.val + 1 by omega,
          show max i.val (k.val + 1) = i.val by omega,
          show e.val - i.val = (e.val - (i.val + 1)) + 1 by omega, List.drop_eq_getElem_cons lt]
        simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append,
          List.nil_append, List.append_nil]
    · have hik : i.val = k.val := by simpa using ‹¬(i != k) = true›
      step*
      rw [r_post, i1_post]
      rw [show min k.val e.val - i.val = 0 by omega,
        show min k.val e.val - (i.val + 1) = 0 by omega,
        show max (i.val + 1) (k.val + 1) = k.val + 1 by omega,
        show max i.val (k.val + 1) = k.val + 1 by omega]
      simp
  · rw [show min k.val e.val - i.val = 0 by scalar_tac,
      show e.val - max i.val (k.val + 1) = 0 by scalar_tac]
    simp
termination_by e.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- `push_without` appends `list[i..e]` without the entry at `k`. -/
@[step] theorem push_without.spec (C : core.marker.Copy D) (list : Slice D) (i e k : Std.Usize)
    (out : alloc.vec.Vec D) (le : e.val ≤ list.length) (fits : out.val.length ≤ i.val) :
    push_without C list i e k out ⦃ r => r.val = out.val ++
      (list.val.drop i.val).take (min k.val e.val - i.val) ++
      (list.val.drop (max i.val (k.val + 1))).take (e.val - max i.val (k.val + 1)) ⦄ := by
  unfold push_without
  step*

/-- A whole list pushed without its entry at `k`. -/
theorem without_all (l : List D) (k : Nat) :
    ([] : List D) ++ (l.drop 0).take (min k l.length - 0) ++
      (l.drop (max 0 (k + 1))).take (l.length - max 0 (k + 1)) = l.take k ++ l.drop (k + 1) := by
  rw [Nat.zero_max, List.nil_append, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (l := l.drop (k + 1)) (by simp)]
  congr 1
  exact List.take_eq_take_min.symm

/-- `push_without` of a whole list into an empty one drops the entry at `k`. -/
theorem push_without_whole (C : core.marker.Copy D) (list : Slice D) (e k : Std.Usize)
    (he : e.val = list.length) :
    push_without C list 0#usize e k (alloc.vec.Vec.new D) ⦃ r =>
      r.val = list.val.take k.val ++ list.val.drop (k.val + 1) ⦄ := by
  apply Std.WP.spec_mono (push_without.spec C list 0#usize e k (alloc.vec.Vec.new D)
    (by omega) (by simp [alloc.vec.Vec.new]))
  intro r hr
  rw [hr, ← without_all list.val k.val, he]
  simp [alloc.vec.Vec.new, Slice.length]

/-- Peaks before the one at `k` that a proof of one location in it folds into the leading
accumulator. -/
def cutN (bw : Bool) (i k : Nat) : Nat := if bw then min i k else k

/-- Peaks after the one at `k` that a proof of one location in it lists individually. -/
def afterN (bw : Bool) (i k len : Nat) : Nat :=
  if bw then min (i - (k + 1)) (len - (k + 1)) else len - (k + 1)

/-- Among valid peaks, `range_layout` of one location overlaps only the peak that holds it. -/
theorem range_layout_one (peaks : Slice element.Peak) (inactive : Std.Usize) (bw : Bool)
    (location e n : Std.U64) (hv : ValidFrom peaks.val 0 n.val) (he : e.val = location.val + 1)
    (hi : inactive.val ≤ peaks.length) (kk : Nat) (hk : kk < peaks.length)
    (hold : HoldsLoc peaks.val[kk] location.val) :
    range.range_layout peaks inactive bw location e ⦃ o => ∃ l, o = some l ∧ l.first.val = kk ∧
      l.last.val = kk + 1 ∧ l.folded.val = cutN bw inactive.val kk ∧
      l.listed_after.val = afterN bw inactive.val kk peaks.length ⦄ := by
  have gk := validFrom_get peaks.val 0 n.val hv kk hk
  have hlen : peaks.length = peaks.val.length := rfl
  have some_ : range.range_layout peaks inactive bw location e ⦃ o =>
      ∃ l, o = some l ∧ l.first.val = kk ⦄ := by
    unfold range.range_layout
    step*
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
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
    all_goals first
      | exact ⟨_, rfl, hf⟩
      | (exfalso; scalar_tac)
      | (exfalso
         have h0 : last.val = kk := by rw [← hf, ‹first = last›]
         have h3 := last_post3 (by omega)
         simp only [h0] at h3
         simp only [HoldsLoc] at hold
         omega)
  obtain ⟨o, ho, l, rfl, hfk⟩ := spec_exists some_
  have full := range_layout.spec peaks inactive bw location e
  rw [ho, Std.WP.spec_ok] at full
  obtain ⟨hfl, hle, -, -, hne, hmid, -, hfold, hlist⟩ := full l rfl
  have ov := one_overlap peaks.val n.val location.val hv l.first.val l.last.val hfl hle hne
    (fun j h a b => by have := hmid j h a b; omega)
  rw [ho]
  simp only [Std.WP.spec_ok]
  refine ⟨l, rfl, hfk, by omega, ?_, ?_⟩
  · rw [hfold, hfk]; rfl
  · rw [hlist, ov.1, hfk]; rfl

section Layout

variable (law : Lawful H A nodes)

set_option maxHeartbeats 2000000 in
include law in
/-- The layout `single_layout` gives a location that the peak at `kk` holds. -/
theorem single_layout_of (n : Std.U64) (i : Std.Usize) (location : Std.U64)
    (pk : alloc.vec.Vec element.Peak) (hp : peaksF law n = some pk) (h64 : pk.length ≤ 64)
    (hv : ValidFrom pk.val 0 n.val) (hn : location.val < n.val) (hi : i.val ≤ pk.length)
    (kk : Nat) (hk : kk < pk.length) (hold : HoldsLoc pk.val[kk] location.val) :
    ∃ l, layoutF law n i location = some l ∧
      l.to_fold.val = foldCountN (cutN (backwardF law) i.val kk) i.val ∧
      l.before.val = leadN (cutN (backwardF law) i.val kk) +
        (kk - cutN (backwardF law) i.val kk) ∧
      l.after.val = afterN (backwardF law) i.val kk pk.length +
        trailN (kk + 1 + afterN (backwardF law) i.val kk pk.length) pk.length ∧
      l.position = pk.val[kk].position ∧ l.height = pk.val[kk].height ∧
      l.start = pk.val[kk].start := by
  have hnn : ¬ location ≥ n := by scalar_tac
  obtain ⟨i1, e4, hi1⟩ : ∃ i1 : Std.U64, location + 1#u64 = ok i1 ∧ i1.val = location.val + 1 := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (UScalar.add_spec (x := location) (y := 1#u64)
      (by scalar_tac))
    exact ⟨x, hx, by simpa using hxp⟩
  have e1 : H.peaks nodes n = ok (some pk) := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (peaks.spec law n)
    rw [hx, hxp, hp]
  have e2 : range.valid_peaks pk.deref 0#usize 0#u64 n = ok true := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (valid_peaks.spec pk.deref 0#usize 0#u64 n)
    rw [hx, hxp.mpr (by simpa [deref_val] using hv)]
  have e3 : H.backward nodes = ok (backwardF law) := Classical.choose_spec law.backward_ok
  have hlen : ¬ pk.len > 64#usize := by scalar_tac
  obtain ⟨x, e5, l, rfl, hlf, hll, hlfo, hlla⟩ := spec_exists (range_layout_one pk.deref i
    (backwardF law) location i1 n (by simpa [deref_val] using hv) hi1
    (by simpa [Slice.length, deref_val] using hi) kk
    (by simpa [Slice.length, deref_val] using hk) (by simpa [deref_val] using hold))
  have hlla' : l.listed_after.val = afterN (backwardF law) i.val kk pk.val.length := by
    simpa [Slice.length, deref_val] using hlla
  have hck : cutN (backwardF law) i.val kk ≤ kk := by simp only [cutN]; split_ifs <;> omega
  have haf : kk + 1 + afterN (backwardF law) i.val kk pk.val.length ≤ pk.val.length := by
    have hk' : kk < pk.val.length := hk
    simp only [afterN]; split_ifs <;> omega
  clear hlla
  have key : range.single_layout H nodes n i location ⦃ o => ∃ l, o = some l ∧
      l.to_fold.val = foldCountN (cutN (backwardF law) i.val kk) i.val ∧
      l.before.val = leadN (cutN (backwardF law) i.val kk) +
        (kk - cutN (backwardF law) i.val kk) ∧
      l.after.val = afterN (backwardF law) i.val kk pk.length +
        trailN (kk + 1 + afterN (backwardF law) i.val kk pk.length) pk.length ∧
      l.position = pk.val[kk].position ∧ l.height = pk.val[kk].height ∧
      l.start = pk.val[kk].start ⦄ := by
    unfold range.single_layout
    simp only [hnn, ↓reduceIte, e1, e2, e3, e4, e5, hlen, bind_tc_ok, Std.bind_tc_eq, Std.bind_ok]
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
    all_goals try (split <;> step*)
    all_goals first
      | (scalar_tac; done)
      | skip
    all_goals refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    all_goals first
      | (rw [peak_post]; simp only [hlf]; done)
      | (rw [i6_post, hlfo]; done)
      | (simp only [leadN, trailN, vec_length]; split_ifs <;> scalar_tac)
  obtain ⟨x, hx, l, rfl, rest⟩ := spec_exists key
  exact ⟨l, layoutF_of law hx, rest⟩

/-- The digests of a re-cut peak list without the opened peak, followed by an opening of that
peak, are a single-element proof that folds as the list does. -/
theorem single_accepts (n : Std.U64) (i : Std.Usize) (location : Std.U64)
    (lay : element.Layout) (hlay : layoutF law n i location = some lay)
    (c a len kk : Nat) (out : List D) (f d : D)
    (hbef : lay.before.val = leadN c + (kk - c))
    (haft : lay.after.val = a + trailN (kk + 1 + a) len)
    (htf : lay.to_fold.val = foldCountN c i.val) (hck : c ≤ kk)
    (hfo : foldPeaksN law out (foldCountN c i.val) = some f)
    (hlen : out.length = leadN c + (kk + 1 + a - c) + (if kk + 1 + a < len then 1 else 0))
    (hat : out[leadN c + (kk - c)]? = some d)
    (hh : lay.height.val < 64 ∧ lay.start.val ≤ location.val ∧
      location.val - lay.start.val < 2 ^ lay.height.val)
    (e : Slice Std.U8) (lp : List D) (hlen' : lp.length = lay.height.val)
    (hrec : ∀ pre post, reconN law e (pre ++ lp ++ post) lay.position lay.height.val
      (location.val - lay.start.val) pre.length = some (d, pre.length + lay.height.val))
    (ds : Slice D) (hds : ds.val = out.take (leadN c + (kk - c)) ++
      out.drop (leadN c + (kk - c) + 1) ++ lp) :
    Accepts law n i location e ds (commitF law n i f) := by
  generalize hk : leadN c + (kk - c) = k at *
  have hkl : k < out.length := by
    rw [hlen, ← hk]; simp only [leadN]; split_ifs <;> omega
  have hd : out[k] = d := by
    rw [List.getElem?_eq_getElem hkl] at hat; exact Option.some.inj hat
  have hT : (out.take k).length = k := List.length_take_of_le (by omega)
  have hR : (out.drop (k + 1)).length = lay.after.val := by
    rw [List.length_drop, hlen, haft, ← hk]; simp only [leadN, trailN]; split_ifs <;> omega
  have hsplit : out.take k ++ d :: out.drop (k + 1) = out := by
    rw [← hd]; simp
  refine ⟨lay, d, f, hlay, ⟨hh.1, hh.2.1, hh.2.2, ?_, ?_⟩, ?_, rfl⟩
  · simp only [Slice.length, hds, List.length_append, hT, hR, hbef]; omega
  · have := hrec (out.take k ++ out.drop (k + 1)) []
    simp only [List.append_nil, List.length_append, hT, hR] at this
    simp only [Slice.length, hds, List.length_append, hT, hR, hbef, hlen']
    rw [this]
  · have e1 : List.take k (out.take k ++ out.drop (k + 1) ++ lp) = out.take k := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have e2 : List.drop k (out.take k ++ out.drop (k + 1) ++ lp) = out.drop (k + 1) ++ lp := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append]
    have e3 : List.take lay.after.val (out.drop (k + 1) ++ lp) = out.drop (k + 1) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [peakListN, hds, hbef, htf, e1, e2, e3, hsplit]
    exact hfo

end Layout

end commonware_verification_merkle.formal
