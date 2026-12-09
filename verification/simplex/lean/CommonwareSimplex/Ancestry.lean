import CommonwareSimplex.Quorum

open Aeneas Aeneas.Std commonware_verification_simplex formal

namespace commonware_verification_simplex.formal.ancestry

private theorem notarizations (n : U32) (members : Slice quorum_model.Member) :
    quorum_model.certified_pair n members (.Notarize 0#u64) (.Notarize 1#u64) = .ok false :=
  quorum.certified_quorum_exclusion.incompatible_pair _ _ _ _ (by rfl)

private theorem finalize_null (n : U32) (members : Slice quorum_model.Member) :
    quorum_model.certified_pair n members (.Finalize 0#u64) .Nullify = .ok false :=
  quorum.certified_quorum_exclusion.incompatible_pair _ _ _ _ (by rfl)

private theorem compare_step (n : U32) (s : model.Comparison) (r : model.Row)
    (inv : s.admitted = true → s.same_parent = true → s.equal_prefix = true) :
    ∃ out, model.compare n s r = .ok out ∧
      (out.admitted = true → out.same_parent = true → out.equal_prefix = true) ∧
      (r.left.isSome → r.right.isSome → out.same_parent = true) := by
  obtain ⟨eqp, par, adm⟩ := s
  cases hl : r.left <;> cases hr : r.right <;> cases eqp <;> cases par <;> cases adm <;>
    simp_all [model.compare, notarizations] <;> split_ifs <;> simp_all

private theorem scan_step (n : U32) (rows : Slice model.Row) (s : model.Comparison) (i : Usize)
    (inv : s.admitted = true → s.same_parent = true → s.equal_prefix = true) :
    ∃ out, model.scan_loop n rows s i = .ok out ∧
      (out.admitted = true → out.same_parent = true → out.equal_prefix = true) := by
  rw [model.scan_loop]
  split
  next guard =>
    have hi : i.val < rows.val.length := guard
    have read := Slice.index_usize_spec rows i hi
    obtain ⟨r, er, _⟩ : ∃ r, rows.index_usize i = .ok r ∧ r = rows.val[i.val] := by
      cases he : rows.index_usize i <;> simp_all
    obtain ⟨out, eo, ho, _⟩ := compare_step n s r inv
    have hs := Usize.add_spec (x := i) (y := 1#usize) (by have := Slice.length_ineq rows; scalar_tac)
    obtain ⟨j, ej, vj⟩ : ∃ j : Usize, i + 1#usize = Result.ok j ∧ j.val = i.val + 1 := by
      cases he : i + 1#usize <;> simp_all
    simpa [er, eo, ej] using scan_step n rows out j ho
  next => exact ⟨s, rfl, inv⟩
termination_by rows.val.length - i.val
decreasing_by omega

private theorem skips (n : U32) (v : U64) (e : model.Edge) (r : model.Row) :
    model.admits_skipped_tip n v e r = .ok false := by
  simp [model.admits_skipped_tip, parent_span.skips_view, parent_span.parent_precedes, finalize_null]
  split_ifs <;> simp

theorem finalized_rotating_prefix.holds : claim% finalized_rotating_prefix := by
  intro n before tip edge
  obtain ⟨s, eqn, inv⟩ := scan_step n before ⟨true,true,true⟩ 0#usize (by simp)
  obtain ⟨out, eo, ho, hp⟩ := compare_step n s tip inv
  cases hl : tip.left <;> cases hr : tip.right <;> cases ha : s.admitted <;>
    simp [finalized_rotating_prefix, model.scan, core.option.Option.is_none, hl, hr,
      eqn, ha, eo, lift, skips] <;> try (split <;> simp [skips]) <;>
    simp_all
  intro accepted
  apply ho accepted
  apply hp <;> simp [hl, hr]

end commonware_verification_simplex.formal.ancestry

#check_claims commonware_verification_simplex.formal.ancestry
