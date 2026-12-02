import CommonwareMerkle.Check
import CommonwareMerkle.Claims

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `spec::claims`, from the proofs in `Claims.lean`: the
hypotheses of `claim%` are the fields of `Lawful`. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.spec.claims

theorem completeness.holds : claim% completeness := by
  intro N D H A nodes p height start elements index
    children leaf node layout fold commit backward as_ref
  exact ok_true (completeness_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, as_ref⟩ p height start elements index)

theorem binding.holds : claim% binding := by
  intro N D H A nodes p height start location a pa b pb
    children leaf node layout fold commit backward as_ref
  exact ok_true (binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, as_ref⟩ p height start location a pa b pb)

theorem root_binding.holds : claim% root_binding := by
  intro N D H A nodes location a na ia da b nb ib db
    children leaf node layout fold commit backward as_ref
  exact ok_true (root_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, as_ref⟩ location a na ia da b nb ib db)

theorem size_binding.holds : claim% size_binding := by
  intro N D H A nodes location a na ia da b nb ib db
    children leaf node layout fold commit backward as_ref
  exact ok_true (size_binding_true
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, as_ref⟩ location a na ia da b nb ib db)

/-- `in_range` compares no digests, so any `as_ref` that returns completes `Lawful`. -/
theorem in_range.holds : claim% in_range := by
  intro N D H nodes leaves inactive location e digests
    children leaf node layout fold commit backward
  exact ok_true (in_range_true (A := ⟨fun _ => ok e⟩)
    ⟨children nodes, leaf nodes, node nodes, layout nodes, fold nodes, commit nodes,
      backward nodes, fun _ => ⟨_, rfl⟩⟩ leaves inactive location e digests)

end commonware_verification_merkle.spec.claims
