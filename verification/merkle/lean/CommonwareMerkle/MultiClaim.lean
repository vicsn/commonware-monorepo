module

public import CommonwareMerkle.MultiExtract

/-! # `multi_binding` returns `true` -/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

open environment.extract

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

set_option maxHeartbeats 4000000 in
theorem multi_binding_true (law : Lawful H A nodes) {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (input : claims.inputs.MultiBinding D E) :
    claims.multi_binding H AE A nodes input ⦃ r =>
      r = true ⦄ := by
  obtain ⟨location, ⟨laV, eaV, paV, ⟨na, ia, daV⟩⟩, ka, ⟨lbV, ebV, pbV, ⟨nb, ib, dbV⟩⟩, kb⟩ := input
  unfold claims.multi_binding
  dsimp only
  generalize alloc.vec.Vec.deref laV = la
  generalize alloc.vec.Vec.deref eaV = ea
  generalize alloc.vec.Vec.deref paV = pa
  generalize alloc.vec.Vec.deref daV = da
  generalize alloc.vec.Vec.deref lbV = lb
  generalize alloc.vec.Vec.deref ebV = eb
  generalize alloc.vec.Vec.deref pbV = pb
  generalize alloc.vec.Vec.deref dbV = db
  step*
  -- The roots fold and commit the listed peaks.
  rw [‹o = some ra›] at o_post
  rw [‹o1 = some rb›] at o1_post
  obtain ⟨LA, hLA, hra⟩ := Option.bind_eq_some_iff.mp o_post.symm
  obtain ⟨fa, hfa, rfl⟩ := Option.map_eq_some_iff.mp hra
  obtain ⟨LB, hLB, hrb⟩ := Option.bind_eq_some_iff.mp o1_post.symm
  obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.mp hrb
  -- The location's index in each proof.
  have hka : ∃ h : ka.val < la.val.length, (la.val[ka.val]'h).val = location.val := by
    have h1 : ka.val < la.length := by scalar_tac
    refine ⟨h1, ?_⟩
    have : i12.val = location.val := by simpa using ‹¬i12 != location›
    rw [← this, i12_post]
  have hkb : ∃ h : kb.val < lb.val.length, (lb.val[kb.val]'h).val = location.val := by
    have h1 : kb.val < lb.length := by scalar_tac
    refine ⟨h1, ?_⟩
    have : i13.val = location.val := by simpa using ‹¬i13 != location›
    rw [← this, i13_post]
  have ea_eq : a = elemF ae (ea.val[ka.val]'(by scalar_tac)) := by rw [a_post, t_post]
  have eb_eq : b = elemF ae (eb.val[kb.val]'(by scalar_tac)) := by rw [b_post, t1_post]
  have differ : elemF ae (ea.val[ka.val]'(by scalar_tac)) ≠ elemF ae (eb.val[kb.val]'(by scalar_tac)) := by
    rw [← ea_eq, ← eb_eq]; exact fun h => ‹¬b1 = true› (b1_post.mpr h)
  rw [ea_eq, eb_eq]
  step with extract_multi.spec law ae location na nb ia ib _ _ LA LB fa fb hLA hLB hfa hfb
    (b2_post.mp ‹_›) ka.val kb.val hka hkb (fun h1 h2 => differ) (by scalar_tac) (by scalar_tac)
  obtain ⟨c, hc, coll⟩ := o2_post (by scalar_tac) (by scalar_tac)
  rw [hc]
  simp only
  rw [← ea_eq, ← eb_eq] at coll
  step*

end commonware_verification_merkle.formal
