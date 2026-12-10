import CommonwareVerification.Check
import CommonwareVerification.Coverage
import CommonwareVerification.Prelude
import CommonwareVerification.Result
import CommonwareVerification.Slice

/-! # What every verification target shares

- `Check`: `#check_claims` and `claim%`, which state and check what is proved of a Rust module of
  claims. Trusted.
- `Prelude`: names the result monad of the pinned Aeneas build. Trusted; every extraction
  includes it.
- `Result`: lemmas about programs that return. Checked.
- `Slice`: specs of slice `==` on bytes and on `u64`. Checked.
- `Coverage`: `#claim_coverage`, which lists what each claim reaches for the coverage report.
  It checks nothing.
-/
