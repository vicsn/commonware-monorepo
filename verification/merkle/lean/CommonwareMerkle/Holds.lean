import CommonwareVerification.Check
import CommonwareMerkle.Claims
import CommonwareMerkle.Frame
import CommonwareMerkle.Keyless
import CommonwareMerkle.RangeClaim
import CommonwareMerkle.MultiClaim
import CommonwareMerkle.MultiReject
import CommonwareMerkle.MultiComplete
import CommonwareMerkle.Overlay
import CommonwareMerkle.Single

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the proofs in `Claims.lean`: the
hypotheses of `claim%` are the fields of `Lawful`. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result CommonwareVerification

namespace commonware_verification_merkle.formal.claims

theorem completeness.holds : claim% completeness := by
  intro N D H A nodes p height start elements index
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (completeness_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ p height start elements index)

theorem binding.holds : claim% binding := by
  intro N D H A nodes p height start location a pa b pb
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ p height start location a pa b pb)

theorem root_binding.holds : claim% root_binding := by
  intro N D H A nodes location a na ia da b nb ib db
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (root_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ location a na ia da b nb ib db)

theorem size_binding.holds : claim% size_binding := by
  intro N D H A nodes location a na ia da b nb ib db
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (size_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ location a na ia da b nb ib db)
theorem range_binding.holds : claim% range_binding := by
  intro N E D H AE A nodes location na ia sa ea da nb ib sb eb db
    children leaf node layout fold commit backward peaks ae as_ref
  exact ok_true (range_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae location na ia sa ea da nb ib sb eb db)

theorem single_range.holds : claim% single_range := by
  intro N E D H AE A nodes leaves inactive location elements digests
    children leaf node layout fold commit backward peaks ae as_ref
  exact ok_true (single_range_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae leaves inactive location elements digests)

theorem multi_binding.holds : claim% multi_binding := by
  intro N E D H AE A nodes location na ia la ea pa da nb ib lb eb pb db
    children leaf node layout fold commit backward peaks ae as_ref
  exact ok_true (multi_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae location na ia la ea pa da nb ib lb eb pb db)

theorem multi_completeness.holds : claim% multi_completeness := by
  intro N E D H AE A nodes inactive elements locations chosen
    children leaf node layout fold commit backward peaks ae as_ref
  exact ok_true (multi_completeness_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae inactive elements locations chosen)

theorem multi_rejects.holds : claim% multi_rejects := by
  intro N E D H AE A nodes leaves inactive locations elements positions digests
    children leaf node layout fold commit backward peaks ae as_ref
  exact ok_true (multi_rejects_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae leaves inactive locations elements positions digests)

/-- `in_range` compares no digests, so any `as_ref` that returns completes `Lawful`. -/
theorem in_range.holds : claim% in_range := by
  intro N D H nodes leaves inactive location e digests
    children leaf node layout fold commit backward peaks
  exact ok_true (in_range_true (A := ⟨fun _ => ok e⟩)
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, fun _ => ⟨_, rfl⟩⟩ leaves inactive location e digests)

/-- `overlay_matches_apply` reads digests only through `as_ref`, which returns. -/
theorem overlay_matches_apply.holds : claim% overlay_matches_apply := by
  intro D C A store anc tip start pos as_ref
  exact ok_true (overlay_proof.overlay_matches_apply_true as_ref store anc tip start pos)

end commonware_verification_merkle.formal.claims

namespace commonware_verification_merkle.qmdb_formal.claims

theorem tags_differ.holds : claim% tags_differ :=
  ok_true tags_differ_true

theorem variable_injective.holds : claim% variable_injective := by
  intro aa va pa fa ab vb pb fb
  exact ok_true (variable_injective_true aa va pa fa ab vb pb fb)

theorem fixed_injective.holds : claim% fixed_injective := by
  intro n aa va pa fa ab vb pb fb
  exact ok_true (fixed_injective_true n aa va pa fa ab vb pb fb)

theorem value_binding.holds : claim% value_binding := by
  intro N D H A nodes location aa va pa fa na ia da ab vb pb fb nb ib db
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (value_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ location aa va pa fa na ia da ab vb pb fb nb ib db)

theorem commit_binding.holds : claim% commit_binding := by
  intro N D H A nodes la ma pa fa na ia da lb mb pb fb nb ib db
    children leaf node layout fold commit backward peaks as_ref
  exact ok_true (commit_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ la ma pa fa na ia da lb mb pb fb nb ib db)

end commonware_verification_merkle.qmdb_formal.claims
