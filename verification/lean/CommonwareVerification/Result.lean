module

public import Aeneas

/-! # Programs that return

Lemmas that turn a postcondition of an extracted program into the value it returns. Checked;
nothing here is trusted. -/

@[expose] public section

namespace CommonwareVerification
open Aeneas Aeneas.Std

/-- A program that satisfies `r = v` returns `ok v`. -/
theorem ok_of_spec {α : Type _} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = .ok v := by
  cases m <;> simp_all

/-- A program that satisfies `r = true` returns `ok true`. -/
theorem ok_true {m : Result Bool} (h : m ⦃ r => r = true ⦄) : m = .ok true :=
  ok_of_spec h

end CommonwareVerification
