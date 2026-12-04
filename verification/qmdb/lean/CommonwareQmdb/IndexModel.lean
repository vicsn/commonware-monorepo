module

public import CommonwareQmdb.Gen.Funs

/-! # Models of a translated key's chain

Pure Lean descriptions of the chain that `storage/src/index/formal.rs` runs production's cursor and
iterator on, that the proofs in `IndexCursor.lean` and `IndexValues.lean` describe the code with.
Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_verification_qmdb.index_formal
open claims.terms model harness

/-- The chain as a list: the inline value, then the overflow values newest first. -/
def orderM (head : Std.U64) (chain : List Std.U64) : List Std.U64 := head :: chain.reverse

/-- The overflow values the model map holds, oldest first. -/
def chainsList (o : Chains) : List Std.U64 :=
  match o.chain with
  | none => []
  | some c => c.val

/-- A program that satisfies a postcondition `r = true` returns `ok true`. -/
theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = ok true := by
  cases m <;> simp_all

end commonware_verification_qmdb.index_formal
