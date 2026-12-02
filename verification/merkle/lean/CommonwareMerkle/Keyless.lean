module

public import CommonwareMerkle.Root
public import CommonwareMerkle.Frame

/-! # What a proof of a keyless operation binds

Proofs of `value_binding` in `storage/src/qmdb/spec/claims.rs`, from root
binding (`Root.lean`) and the injectivity of the encoding (`Frame.lean`). Checked; nothing here
is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.qmdb_spec

open spec spec.extract

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

theorem value_binding_true (law : Lawful H A nodes) (location : Std.U64) (aa : Bool)
    (va : Slice Std.U8) (pa : Bool) (fa : Slice Std.U8) (na : Std.U64) (ia : Std.Usize)
    (da : Slice D) (ab : Bool) (vb : Slice Std.U8) (pb : Bool) (fb : Slice Std.U8)
    (nb : Std.U64) (ib : Std.Usize) (db : Slice D) :
    claims.value_binding H A nodes location aa va pa fa na ia da ab vb pb fb nb ib db ⦃ r =>
      r = true ⦄ := by
  unfold claims.value_binding
  step*
  have h : encV aa pa va.val fa.val = encV ab pb vb.val fb.val := by
    have := congrArg Slice.val (b5_post.mp ‹b5 = true›)
    simpa [alloc.vec.Vec.deref, a_post, b3_post] using this
  rcases encV_inj aa pa ab pb _ _ _ _ h with same | conflict
  · exact absurd (b2_post.mpr same) ‹¬b2 = true›
  · exact r_post.mpr conflict

end commonware_verification_merkle.qmdb_spec
