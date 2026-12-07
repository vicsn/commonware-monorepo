import CommonwareVerification.Check
import CommonwareQmdb.WalkFloor
import CommonwareQmdb.Index
import CommonwareQmdb.Exclusion

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of the three `formal::claims` modules, from the proofs in `WalkFloor.lean`, `Index.lean` and `Exclusion.lean`. Checked;
nothing here is trusted. Like `Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result CommonwareVerification

namespace commonware_storage.qmdb.floor.formal

namespace claims

theorem walk_keeps_floor.holds : claim% walk_keeps_floor := by
  intro floor tip entries skips active stop
  exact ok_true (walk_keeps_floor_true floor tip entries skips active stop)

end claims
end commonware_storage.qmdb.floor.formal

namespace commonware_storage.index.formal.claims

theorem chain_visits.holds : claim% chain_visits := by
  intro head chain
  exact ok_true (chain_visits_true head chain)

theorem update_replaces.holds : claim% update_replaces := by
  intro head chain steps new
  exact ok_true (update_replaces_true head chain steps new)

theorem insert_appends.holds : claim% insert_appends := by
  intro head chain new
  exact ok_true (insert_appends_true head chain new)

end commonware_storage.index.formal.claims

namespace commonware_storage.qmdb.current.ordered.formal.claims

theorem exclusion_sound.holds : claim% exclusion_sound := by
  intro keys nexts i query
  exact ok_true (exclusion_sound_true keys nexts i query)

theorem exclusion_complete.holds : claim% exclusion_complete := by
  intro keys nexts query
  exact ok_true (exclusion_complete_true keys nexts query)

end commonware_storage.qmdb.current.ordered.formal.claims
