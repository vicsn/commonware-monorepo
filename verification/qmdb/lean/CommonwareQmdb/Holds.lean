import CommonwareVerification.Check
import CommonwareQmdb.WalkFloor
import CommonwareQmdb.Index
import CommonwareQmdb.Exclusion

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, `index_formal::claims` and
`ordered::formal::claims`, from the proofs in `WalkFloor.lean`, `Index.lean` and
`Exclusion.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this
file is not a module.
-/

open Aeneas Aeneas.Std Result CommonwareVerification

namespace commonware_verification_qmdb.formal

namespace claims

theorem walk_keeps_floor.holds : claim% walk_keeps_floor := by
  intro input
  exact ok_true (walk_keeps_floor_true input)

end claims
end commonware_verification_qmdb.formal

namespace commonware_verification_qmdb.index_formal.claims

theorem chain_visits.holds : claim% chain_visits := by
  intro M tally copy env input _ _ _
  exact ok_true (chain_visits_true tally copy env input)

theorem update_replaces.holds : claim% update_replaces := by
  intro M tally copy env input _ _ _
  exact ok_true (update_replaces_true tally copy env input)

theorem insert_appends.holds : claim% insert_appends := by
  intro M tally copy env input added _ _
  exact ok_true (insert_appends_true tally copy env added input)

end commonware_verification_qmdb.index_formal.claims

namespace commonware_verification_qmdb.ordered.formal.claims

theorem exclusion_sound.holds : claim% exclusion_sound := by
  intro input
  exact ok_true (exclusion_sound_true input)

theorem exclusion_complete.holds : claim% exclusion_complete := by
  intro input
  exact ok_true (exclusion_complete_true input)

end commonware_verification_qmdb.ordered.formal.claims
