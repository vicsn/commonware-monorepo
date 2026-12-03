import CommonwareMerkle.Check
import CommonwareQmdb.Walk

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `spec::claims`, from the proofs in `Walk.lean`. Checked;
nothing here is trusted. Like `Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result

namespace commonware_verification_qmdb.spec

/-- A program that satisfies a postcondition `r = true` returns `ok true`. -/
theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = ok true := by
  cases m <;> simp_all

namespace claims

theorem floor_walk.holds : claim% floor_walk := by
  intro floor tip entries skips active stops
  exact ok_true (floor_walk_true floor tip entries skips active stops)

end claims
end commonware_verification_qmdb.spec
