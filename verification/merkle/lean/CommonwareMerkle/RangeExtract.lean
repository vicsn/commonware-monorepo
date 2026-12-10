module

public import CommonwareMerkle.RangeSingle

/-! # Two range proofs that open a location to different elements under one root collide -/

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

set_option maxHeartbeats 8000000 in
include law ae in
/-- `single_of_range` turns a range proof that is listed and folded, and that opens a location,
into a single-element proof of that location that `root_digest` accepts with the same root. -/
theorem single_of_range.spec (location n s : Std.U64) (i : Std.Usize) (els : Slice E)
    (digests : Slice D) (L : range.Listed D) (u : alloc.vec.Vec (Std.U64 × D)) (f : D)
    (hl : range.range_list H AE nodes n i s (UScalar.cast .U64 els.len) els digests false
      (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok L, u))
    (hf : foldPeaksN law L.list.val L.to_fold.val = some f)
    (inr : s.val ≤ location.val ∧ location.val - s.val < els.length) :
    single_of_range H AE nodes location n i s els digests ⦃ r => ∃ ds, r = some ds ∧
      ds.val.length < Usize.max ∧ location.val < n.val ∧
      Accepts law n i location (elemF ae (els.val[location.val - s.val]'inr.2)) ds.deref
        (commitF law n i f) ⦄ := by
  -- What the listing says.
  have sp := range_list.spec law ae n i s (UScalar.cast .U64 els.len) els digests
    (alloc.vec.Vec.new (Std.U64 × D))
  rw [hl, Std.WP.spec_ok] at sp
  obtain ⟨hu, LL⟩ := sp
  have L0 := LL L rfl
  simp only at hu
  subst hu
  have hs : range.range_list H AE nodes n i s (UScalar.cast .U64 els.len) els digests false
      (alloc.vec.Vec.new (Std.U64 × D)) ⦃ r => r = (.Ok L, alloc.vec.Vec.new (Std.U64 × D)) ⦄ := by
    rw [hl]; simp
  have hc := cast_len_u64 els
  obtain ⟨pk, last, ds0, hpk, h64, hvk, hc0, hsnk, hel, hi, hfl, hll, heb, -, hmid, hlast, hfold,
    htail, htf, hhead, hhd, hrb, hlist⟩ := id L0
  simp only [vec_length] at h64 hi hll
  -- One peak holds the location, and the layout of the location opens it.
  obtain ⟨kk, hk, hold⟩ := validFrom_cover pk.val 0 _ hvk location.val (Nat.zero_le _)
    (by omega)
  have kb := k_bounds pk.val n.val s.val (UScalar.cast .U64 els.len).val L.first.val last kk
    location.val hvk hll heb hlast (by omega) hk hold
  have hloc : location.val < n.val := by omega
  obtain ⟨lay, hlay, ltf, lbef, laft, lpos, lhei, lsta⟩ := single_layout_of law n i location pk
    hpk h64 hvk hloc hi kk hk hold
  have e1 : H.peaks nodes n = ok (some pk) := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (peaks.spec law n)
    rw [hx, hxp, hpk]
  have hnn : ¬ location ≥ n := by scalar_tac
  have hrl : ∀ (b : Bool) (e : Std.U64), b = backwardF law → e.val = location.val + 1 →
      range.range_layout pk.deref i b location e ⦃ o => ∃ l, o = some l ∧ l.first.val = kk ∧
        l.last.val = kk + 1 ∧ l.folded.val = cutN (backwardF law) i.val kk ∧
        l.listed_after.val = afterN (backwardF law) i.val kk pk.deref.length ⦄ := by
    intro b e hb he
    subst hb
    exact range_layout_one pk.deref i _ location e n (by simpa [deref_val] using hvk) he
      (by simpa [Slice.length, deref_val] using hi) kk
      (by simpa [Slice.length, deref_val] using hk) (by simpa [deref_val] using hold)
  have hcL : L.folded.val ≤ cutN (backwardF law) i.val kk := by
    rw [hfold]; simp only [cutN]; split_ifs <;> omega
  have hck : cutN (backwardF law) i.val kk ≤ kk := by simp only [cutN]; split_ifs <;> omega
  have hτL : kk + 1 + afterN (backwardF law) i.val kk pk.val.length ≤ L.tail.val := by
    rw [htail]; simp only [afterN, vec_length]; split_ifs <;> omega
  have hrc : ∀ (c τ : Std.Usize), c.val = cutN (backwardF law) i.val kk →
      τ.val = kk + 1 + afterN (backwardF law) i.val kk pk.val.length →
      recut H nodes L c τ ⦃ o => ∃ out, o = some out ∧
        foldPeaksN law out.val (foldCountN c.val i.val) = some f ∧
        out.val.length = leadN c.val + (τ.val - c.val) +
          (if τ.val < pk.length then 1 else 0) ∧
        ∃ cj, ∃ dk : List D × D, ∃ ck, rebuildPeaksN law ae s.val (s.val + els.length) els.val
            (digests.val.drop L.head.val) pk.val L.first.val kk 0 = some (dk.1, cj) ∧
          rebuildN law ae s.val (s.val + els.length) els.val (digests.val.drop L.head.val)
            pk.val[kk].position pk.val[kk].height.val pk.val[kk].start.val cj =
            some (dk.2, ck) ∧
          out.val[leadN c.val + (kk - c.val)]? = some dk.2 ⦄ := fun c τ h1 h2 =>
    recut_side law ae n i s els digests L f L0 hf pk hpk location.val kk inr hk hold c τ
      (by omega) (by omega) (by omega) (by omega)
      (fun b => by rw [h1, h2]; simp only [cutN, afterN, b, ↓reduceIte]; omega)
      (fun b => by
        rw [h2]; simp only [afterN, b, ↓reduceIte, Bool.false_eq_true, vec_length]; omega)
  have hdl : pk.deref.length = pk.val.length := by simp [Slice.length, deref_val]
  simp only [vec_length] at laft
  have haf : kk + 1 + afterN (backwardF law) i.val kk pk.val.length ≤ pk.val.length := by
    simp only [afterN]; split_ifs <;> omega
  have hp := hold
  simp only [HoldsLoc] at hp
  have hus : 200 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits]

  have hpw := push_without_whole (D := D) H.coremarkerCopyInst
  unfold single_of_range
  step
  subst_vars
  step with hs
  subst_vars
  simp only [e1, hnn, ↓reduceIte, bind_tc_ok, Std.bind_tc_eq, Std.bind_ok]
  step*
  all_goals try (split <;> step*)
  -- No overflow, and the range ends inside the structure.
  all_goals first
    | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac; done)
    | (exfalso; simp only [u64_max_val, u64_rmax] at *; scalar_tac; done)
    | (simp only [len_val, Slice.length, deref_val]; done)
    | skip
  -- The layout and the re-cut list.
  all_goals
    obtain rfl : l = layout := Option.some.inj (o1_post.symm.trans ‹o1 = some layout›)
    have elist := o2_post.symm.trans ‹o2 = some list›
    simp only [Option.some.injEq] at elist
    subst elist
    have e10 : i11.val = s.val + els.length := by rw [i11_post, i10_post, hc]
    have eτ : tail.val = kk + 1 + afterN (backwardF law) i.val kk pk.val.length := by
      rw [tail_post, o1_post1, o1_post3, hdl]
    rw [o1_post2] at o2_post1 o2_post5
    rw [o1_post2, eτ, vec_length] at o2_post2
    simp only [e10, s2_post, deref_val, kk_post] at r1_post
    have e7 : i8.val = leadN (cutN (backwardF law) i.val kk) +
        (kk - cutN (backwardF law) i.val kk) := by
      simp only [leadN]; split_ifs <;> scalar_tac
    have hol : out.val.length ≤ 66 := by
      rw [out_post, deref_val]
      simp only [List.length_append, List.length_take, List.length_drop, o2_post2, leadN]
      split_ifs <;> omega
  -- The peaks before the one that holds the location are rebuilt.
  all_goals first
    | (exfalso; rw [‹r1 = core.result.Result.Err _›] at r1_post; simp only at r1_post
       rw [o2_post3] at r1_post; cases r1_post; done)
    | skip
  all_goals
    rw [‹r1 = core.result.Result.Ok _›] at r1_post
    obtain ⟨dsr, hdsr, -⟩ := r1_post
    rw [o2_post3] at hdsr
    simp only [Option.some.injEq, Prod.mk.injEq] at hdsr
    obtain ⟨-, ecj⟩ := hdsr
    have hph : p.height.val < 64 := by rw [p_post]; simp only [kk_post]; exact hp.1
  -- Room for the opening.
  all_goals first
    | (show _ + _ < Usize.max; omega)
    | skip
  -- The opening of the peak.
  all_goals
    subst p_post
    simp only [e10, s2_post, kk_post, ← ecj] at o3_post
    obtain ⟨lp0, hsome, hlp0, hrec0⟩ := openN_recon law ae s.val (s.val + els.length) els.val
      (digests.val.drop L.head.val) location.val inr.1 (by omega) inr.2 _ _ _ cj dk.2 ck
      hp.2.1 (by omega) o2_post4
    rcases o3_post with ⟨hno, hn⟩ | ⟨lp, cu, hop, hcu, hout1, hlp⟩
  all_goals first
    | (exfalso; rw [hsome] at hno; cases hno; done)
    | (exfalso; have := hcu.symm.trans ‹o3 = none›; cases this; done)
    | skip
  all_goals
    refine ⟨out1, rfl, ?_, hloc, ?_⟩
    · rw [hout1, List.length_append, hlp]; omega
    · obtain rfl : lp0 = lp := by
        rw [hsome] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        exact hop.1
      exact single_accepts law n i location lay hlay _ _ pk.val.length kk _ f dk.2 lbef laft ltf
        hck o2_post1 o2_post2 o2_post5 (by rw [lhei, lsta]; exact hp) _ lp0
        (by rw [lhei]; exact hlp0) (by rw [lpos, lhei, lsta]; exact hrec0) out1.deref
        (by rw [deref_val, hout1, out_post, deref_val, e7])

set_option maxHeartbeats 4000000 in
include law ae in
/-- `extract_range` finds a collision for two range proofs that are listed and folded to roots
of the same bytes and open a location to different elements. -/
theorem extract_range.spec (location na nb sa sb : Std.U64) (ia ib : Std.Usize)
    (ea eb : Slice E) (da db : Slice D) (La Lb : range.Listed D)
    (ua ub : alloc.vec.Vec (Std.U64 × D)) (fa fb : D)
    (hla : range.range_list H AE nodes na ia sa (UScalar.cast .U64 ea.len) ea da false
      (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok La, ua))
    (hlb : range.range_list H AE nodes nb ib sb (UScalar.cast .U64 eb.len) eb db false
      (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok Lb, ub))
    (hfa : foldPeaksN law La.list.val La.to_fold.val = some fa)
    (hfb : foldPeaksN law Lb.list.val Lb.to_fold.val = some fb)
    (same_root : viewF law (commitF law na ia fa) = viewF law (commitF law nb ib fb))
    (ina : sa.val ≤ location.val ∧ location.val - sa.val < ea.length)
    (inb : sb.val ≤ location.val ∧ location.val - sb.val < eb.length)
    (differ : elemF ae (ea.val[location.val - sa.val]'ina.2) ≠
      elemF ae (eb.val[location.val - sb.val]'inb.2)) :
    extract_range H AE A nodes location (elemF ae (ea.val[location.val - sa.val]'ina.2))
        (elemF ae (eb.val[location.val - sb.val]'inb.2)) na ia sa ea da nb ib sb eb db ⦃ r =>
      ∃ c, r = some c ∧
      Collides law (elemF ae (ea.val[location.val - sa.val]'ina.2))
        (elemF ae (eb.val[location.val - sb.val]'inb.2)) c ⦄ := by
  obtain ⟨o, ho, dsa, rfl, rooma, hna, acca⟩ := spec_exists (single_of_range.spec law ae location
    na sa ia ea da La ua fa hla hfa ina)
  obtain ⟨o1, ho1, dsb, rfl, roomb, hnb, accb⟩ := spec_exists (single_of_range.spec law ae
    location nb sb ib eb db Lb ub fb hlb hfb inb)
  unfold extract_range
  simp only [ho, ho1, bind_tc_ok, Std.bind_tc_eq, Std.bind_ok]
  apply Std.WP.spec_mono (extract_root.spec law location _ na ia dsa.deref location _ nb ib
    dsb.deref (by simpa [Slice.length, deref_val] using rooma)
    (by simpa [Slice.length, deref_val] using roomb))
  intro r hr
  exact hr (Or.inl ⟨differ, rfl⟩) _ _ hna acca hnb accb same_root

end commonware_verification_merkle.formal
