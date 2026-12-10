import Lean

/-! # Which extracted functions the claims of a module reach

`#claim_coverage ns` prints, for every claim of the Rust module `ns` (each definition directly in
the namespace), the claim itself and every extracted function (or constant) that the claim calls,
directly or through other extracted functions, one per line as tab-separated fields: the claim, the Lean name, the Rust
path and the source file and lines that Aeneas records in the function's doc comment.

It follows the bodies of definitions, not proofs, and from a block of mutually recursive
definitions to every definition of the block, and only constants under the root namespace of
`ns` (the extracted crate), so it stops at Aeneas's library. It reports and checks nothing, so it
is not part of the trusted base.
-/

open Lean Elab Command

namespace ClaimCoverage

/-- The constants that the definition `c` uses, or none if `c` is not a definition. -/
def uses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants
  | some (.opaqueInfo d) => d.value.getUsedConstants
  | _ => #[]

/-- Whether `c` is the auxiliary definition that a block of mutually recursive definitions is
compiled to. Its body holds every function of the block, which are defined as projections of it,
so a call reaches the others only through it. -/
def isMutual (c : Name) : Bool :=
  match c with
  | .str _ "mutual" => true
  | _ => false

/-- For each mutual block under `root`, the definitions that project it. -/
def projections (env : Environment) (root : Name) : NameMap (Array Name) :=
  env.constants.fold (init := {}) fun acc n info =>
    match info with
    | .defnInfo d =>
      if root.isPrefixOf n && !isMutual n then
        d.value.getUsedConstants.foldl (init := acc) fun acc m =>
          if isMutual m then acc.insert m (((acc.get? m).getD #[]).push n) else acc
      else acc
    | _ => acc

/-- Every constant under `root` that `claim` reaches through definition bodies, itself excluded. -/
partial def reach (env : Environment) (blocks : NameMap (Array Name)) (root claim : Name) :
    Array Name := Id.run do
  let mut seen : NameSet := NameSet.empty.insert claim
  let mut stack := #[claim]
  let mut out := #[]
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    let next := uses env c ++ (if isMutual c then (blocks.get? c).getD #[] else #[])
    for d in next do
      if root.isPrefixOf d && !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
        out := out.push d
  return out

/-- The Rust path, source file and lines of a doc comment Aeneas wrote, as tab-separated fields:
`[path]:` or `[path]` on the first line and `Source: 'file', lines a:b-c:d` after it. -/
def location (doc : String) : Option String := do
  let first := (doc.splitOn "\n").headD ""
  let path : String := (first.splitOn "[").drop 1 |> "[".intercalate
  let cut := if path.endsWith "]:" then 2 else 1
  let path := (path.toList.take (path.length - cut)) |> String.ofList
  let source := (doc.splitOn "Source: '").getD 1 ""
  guard (!path.isEmpty && !source.isEmpty)
  let file := (source.splitOn "'").headD ""
  let lines := ((source.splitOn "lines ").getD 1 "").takeWhile (fun c => c != '\n' && c != ' ') |>.toString
  let start := (lines.splitOn ":").headD ""
  let stop := ((lines.splitOn "-").getD 1 "").splitOn ":" |>.headD ""
  return s!"{path}\t{file}\t{start}\t{stop}"

elab "#claim_coverage " ns:ident : command => do
  let ns := ns.getId
  let env ← getEnv
  let root := ns.getRoot
  let claims := env.constants.fold (init := #[]) fun acc n info =>
    match info with
    | .defnInfo _ => if n.getPrefix == ns then acc.push n else acc
    | _ => acc
  let claims := claims.qsort (·.toString < ·.toString)
  let blocks := projections env root
  for claim in claims do
    for c in #[claim] ++ (reach env blocks root claim).qsort (·.toString < ·.toString) do
      let some (.defnInfo _) := env.find? c | continue
      let some doc ← findDocString? env c | continue
      let some loc := location doc | continue
      IO.println s!"{claim.getString!}\t{c}\t{loc}"
  logInfo m!"{claims.size} claims of {ns}"

end ClaimCoverage
