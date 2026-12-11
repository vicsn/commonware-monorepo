import Lean
import Commonware.Core.Wp

/-!
# Claims

A claim is a Rust function that returns `bool`, in a `formal` module beside the code it
speaks about (for example runtime/src/iobuf/buf/formal/claims.rs). The extractor turns it into a
Lean definition like any other function. This file says what it means for a claim to hold, and
`#check_claims` makes the build refuse a claim without a theorem that says so.

A claim holds when it returns `true` on every input and every world, leaves the world as it was,
and neither panics, crashes, diverges nor reaches undefined behaviour. So `Holds` is also a
termination and panic-freedom statement.
-/

namespace Commonware.Claims

/-- The computation `m` returns `true` on every world, does not change it, and has no other
outcome. -/
def Holds (m : M Bool) : Prop :=
  ∀ w : World, wp m { ok := fun r w' => r = true ∧ w' = w } w

open Lean Elab Command Meta in
/-- `#check_claims ns` fails unless every definition directly in the namespace `ns` has a
theorem `<name>.holds` of type `∀ input, Holds (<name> input)`, and every such theorem
depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#check_claims " ns:ident : command => do
  let env ← getEnv
  let ns := ns.getId
  let mut claims : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if n.getPrefix == ns && ci.isDefinition && !n.isInternal && !n.isInaccessibleUserName then
      claims := claims.push n
  claims := claims.qsort Name.lt
  if claims.isEmpty then throwError "no claim in namespace {ns}"
  for c in claims do
    let some hc := env.find? (c ++ `holds)
      | throwError "claim {c} has no theorem {c ++ `holds}"
    let ok ← liftTermElabM <| do
      let cls ← mkConstWithFreshMVarLevels c
      let ty ← inferType cls
      forallTelescope ty fun xs _ => do
        let expected ← mkForallFVars xs
          (← mkAppM ``Holds #[mkAppN cls xs])
        isDefEq expected hc.type
    unless ok do
      throwError "{c ++ `holds} does not state `∀ input, Holds ({c} input)`"
    let axs ← Lean.collectAxioms (c ++ `holds)
    let bad := axs.filter fun a =>
      a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      throwError "{c ++ `holds} depends on {bad}"
  logInfo m!"{claims.size} claims in {ns}, each with a kernel-checked theorem"

end Commonware.Claims
