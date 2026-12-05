import CommonwareMerkle.Check
import CommonwareQmdb.Walk
import CommonwareQmdb.Index
import CommonwareQmdb.Exclusion

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the proofs in `Walk.lean`, `Index.lean` and `Exclusion.lean`. Checked;
nothing here is trusted. Like `Check.lean`, which it imports, this file is not a module.
-/

open Aeneas Aeneas.Std Result

namespace commonware_verification_qmdb.formal

/-- A program that satisfies a postcondition `r = true` returns `ok true`. -/
theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = ok true := by
  cases m <;> simp_all

namespace claims

theorem walk_starts.holds : claim% walk_starts := by
  intro floor tip entries skips
  exact ok_true (walk_starts_true floor tip entries skips)

theorem reach_stops_at.holds : claim% reach_stops_at := by
  intro floor «end» entries skips loc
  exact ok_true (reach_stops_at_true floor «end» entries skips loc)

theorem decide_passes_one.holds : claim% decide_passes_one := by
  intro floor «end» entries skips
  exact ok_true (decide_passes_one_true floor «end» entries skips)

theorem exhaust_within.holds : claim% exhaust_within := by
  intro floor «end» entries skips
  exact ok_true (exhaust_within_true floor «end» entries skips)

end claims
end commonware_verification_qmdb.formal

namespace commonware_verification_qmdb.index_formal.claims

theorem chain_visits.holds : claim% chain_visits := by
  intro head chain
  exact ok_true (chain_visits_true head chain)

theorem update_replaces.holds : claim% update_replaces := by
  intro head chain steps new
  exact ok_true (update_replaces_true head chain steps new)

theorem insert_appends.holds : claim% insert_appends := by
  intro head chain new
  exact ok_true (insert_appends_true head chain new)

end commonware_verification_qmdb.index_formal.claims

namespace commonware_verification_qmdb.ordered.formal.claims

theorem exclusion_sound.holds : claim% exclusion_sound := by
  intro keys nexts i query
  exact commonware_verification_qmdb.index_formal.ok_true (exclusion_sound_true keys nexts i query)

theorem exclusion_complete.holds : claim% exclusion_complete := by
  intro keys nexts query
  exact commonware_verification_qmdb.index_formal.ok_true (exclusion_complete_true keys nexts query)

end commonware_verification_qmdb.ordered.formal.claims
