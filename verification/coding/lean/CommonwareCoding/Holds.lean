import CommonwareVerification.Check
import CommonwareCoding.Completeness
import CommonwareCoding.Correct
import CommonwareCoding.Agree
import CommonwareCoding.AllOrNothing
import CommonwareCoding.Unique
import CommonwareCoding.Rejections
import CommonwareCoding.CheckBinds
import CommonwareCoding.Order

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the theorems `<claim>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std

namespace commonware_verification_coding.formal.claims
open commonware_verification_coding.formal

theorem encoded_shards_check.holds : claim% encoded_shards_check := by
  intros; apply completeness.encoded_shards_check_true <;> assumption

theorem encoded_shards_decode.holds : claim% encoded_shards_decode := by
  intros; apply correct.encoded_shards_decode_true <;> assumption

theorem decodes_agree.holds : claim% decodes_agree := by
  intros; apply agree.decodes_agree_true <;> assumption

theorem decoding_is_all_or_nothing.holds : claim% decoding_is_all_or_nothing := by
  intros; apply allornothing.decoding_is_all_or_nothing_true <;> assumption

theorem decode_commits_canonically.holds : claim% decode_commits_canonically := by
  intros; apply unique.decode_commits_canonically_true <;> assumption

theorem forged_codeword_fails.holds : claim% forged_codeword_fails := by
  intros; apply agree.forged_codeword_fails_true <;> assumption

theorem decode_rejects_other_commitments.holds : claim% decode_rejects_other_commitments := by
  intros; apply rejections.decode_rejects_other_commitments_true <;> assumption

theorem check_binds.holds : claim% check_binds := by
  intros; apply checkbinds.check_binds_true <;> assumption

theorem decode_ignores_order.holds : claim% decode_ignores_order := by
  intros; apply order.decode_ignores_order_true <;> assumption

theorem decode_rejects_duplicates.holds : claim% decode_rejects_duplicates := by
  intros; apply rejections.decode_rejects_duplicates_true <;> assumption

end commonware_verification_coding.formal.claims
