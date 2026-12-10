module

public import CommonwareMerkle.Pair
public import CommonwareMerkle.Frame

/-! # What a proof of a keyless operation binds

Proofs of `value_binding` and `commit_binding` in `storage/src/qmdb/formal/claims.rs`, from root
binding (`Root.lean`) and the injectivity of the encoding (`Frame.lean`). Checked; nothing here
is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.qmdb_formal
open formal_hash (bytes_eq same)
open claims.terms environment.harness

open formal formal.environment.extract

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

theorem value_binding_true (law : Lawful H A nodes) (input : claims.inputs.ValueBinding D) :
    claims.value_binding H A nodes input ⦃ r =>
      r = true ⦄ := by
  obtain ⟨location, ⟨⟨aa, vaV, pa, faV⟩, ⟨na, ia, daV⟩⟩, ⟨⟨ab, vbV, pb, fbV⟩, ⟨nb, ib, dbV⟩⟩⟩ := input
  unfold claims.value_binding
  dsimp only
  generalize alloc.vec.Vec.deref vaV = va
  generalize alloc.vec.Vec.deref faV = fa
  generalize alloc.vec.Vec.deref daV = da
  generalize alloc.vec.Vec.deref vbV = vb
  generalize alloc.vec.Vec.deref fbV = fb
  generalize alloc.vec.Vec.deref dbV = db
  step*
  have h : encV aa pa va.val fa.val = encV ab pb vb.val fb.val := by
    have := congrArg Slice.val (b5_post.mp ‹b5 = true›)
    simpa [alloc.vec.Vec.deref, a_post, b3_post] using this
  rcases encV_inj aa pa ab pb _ _ _ _ h with same | conflict
  · exact absurd (b2_post.mpr same) ‹¬b2 = true›
  · exact r_post.mpr conflict

theorem commit_binding_true (law : Lawful H A nodes) (input : claims.inputs.CommitBinding D) :
    claims.commit_binding H A nodes input ⦃ r =>
      r = true ⦄ := by
  obtain ⟨⟨la, maV, pa, faV, ⟨na, ia, daV⟩⟩, ⟨lb, mbV, pb, fbV, ⟨nb, ib, dbV⟩⟩⟩ := input
  unfold claims.commit_binding
  dsimp only
  generalize alloc.vec.Vec.deref maV = ma
  generalize alloc.vec.Vec.deref faV = fa
  generalize alloc.vec.Vec.deref daV = da
  generalize alloc.vec.Vec.deref mbV = mb
  generalize alloc.vec.Vec.deref fbV = fb
  generalize alloc.vec.Vec.deref dbV = db
  by_cases sizes : na = nb ∧ ia = ib
  · obtain ⟨rfl, rfl⟩ := sizes
    step*
    -- Equal encodings of different commits: the metadata encodings conflict.
    all_goals first
      | (have h : encV false pa ma.val fa.val = encV false pb mb.val fb.val := by
           have := congrArg Slice.val (b5_post.mp ‹b5 = true›)
           simpa [alloc.vec.Vec.deref, a_post, b3_post] using this
         rcases encV_inj false pa false pb _ _ _ _ h with same | conflict
         · exact absurd (b2_post.mpr same) ‹¬b2 = true›
         · exact r_post.mpr (by simpa using conflict)
         done)
      | skip
    -- Both commits are at the last location, so at the same one: root binding applies.
    all_goals
      have hl : lb = la := by
        have e1 : la.val = i.val := by simpa using ‹¬(la != i) = true›
        have e2 : lb.val = i1.val := by simpa using ‹¬(lb != i1) = true›
        apply UScalar.eq_of_val_eq
        scalar_tac
      subst hl
      have differ : a.deref ≠ b3.deref := fun h => ‹¬b5 = true› (b5_post.mpr h)
      obtain ⟨c, hc, coll⟩ := o_post (Or.inl differ) ra rb (r_post ra ‹_›).1 (r_post ra ‹_›).2
        (r1_post rb ‹_›).1 (r1_post rb ‹_›).2
        (b4_post.mp ‹_›)
      simp_all
  · step*
    -- Different sizes: the commitments collide, whatever the locations.
    all_goals try subst ‹na = nb›
    all_goals
      obtain ⟨c, hc, coll⟩ := o_post
        (by by_contra h; simp only [not_or, not_not] at h; exact sizes (by simpa using h.2))
        ra rb (r_post ra ‹_›).1 (r_post ra ‹_›).2 (r1_post rb ‹_›).1 (r1_post rb ‹_›).2
        (b4_post.mp ‹_›)
      simp_all

end commonware_verification_merkle.qmdb_formal
