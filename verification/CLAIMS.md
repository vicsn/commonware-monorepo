# Claims written in Rust

An experiment: state what is proved as Rust functions that return `true`, as the Aeneas line of
this repository does (`verification/README.md` there), but extract them with this tree's own
extractor instead of Charon and Aeneas. It is a pilot with three claims.

## The shape

```text
 runtime/src/iobuf/buf/formal.rs            declares the files below, only under feature `formal`
 runtime/src/iobuf/buf/formal/claims.rs     fn claim(input: &inputs::Claim) -> bool
 runtime/src/iobuf/buf/formal/claims/inputs.rs   what a claim quantifies over
 runtime/src/iobuf/buf/formal/tests.rs      the claims run on production
 verification/targets.toml                  root "commonware_runtime::iobuf::buf::formal::claims::*"
 verification/fields.toml                   proof-side field names of the input structs
 verification/lean/Commonware/Claims/Holds.lean         Holds, #check_claims
 verification/lean/Commonware/Claims/RuntimeIobuf.lean  one `<claim>.holds` per claim
```

A claim is a total Rust function of one input struct that returns `bool`. A premise is written
`if !premise { return true; }`. The extractor emits it like any function, next to the production
functions it calls (here the private `resolve_range` of `IoBuf::slice`). `Holds m` says that `m`
returns `true` on every world, leaves the world as it was, and has no other outcome: no panic,
crash, divergence or undefined behaviour. `#check_claims ns` fails unless every definition
directly in `ns` has a theorem `<name>.holds : ∀ input, Holds (<name> input)` that depends on no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

The Rust is production code compiled under a feature, so the claims see private items, and a
claim that stops compiling or changes meaning changes the extraction. The feature is
`commonware-runtime/formal`; `extractor/extract.sh` turns it on.

## What the three claims say

| Claim | Statement |
| --- | --- |
| `resolve_range_exact` | for `start <= end <= len`, `resolve_range(len, start..end) == (start, end)`, with no panic |
| `resolve_range_from` | for `start <= len`, `resolve_range(len, start..) == (start, len)`, with no panic |
| `resolve_range_full` | `resolve_range(len, ..) == (0, len)`, with no panic |

Each is proved from `LawProof.wp_resolve_range`, which the paged and buffer proofs already use.

## Findings

- The claim layout of the Aeneas line carries over without a change to the extractor. The claim
  is an ordinary root, its input a generated struct, and `Holds` is a `wp` statement.
- The Lean side needs about 15 lines of statement (`Holds`) and a 60 line guard. Reviewing a
  claim is reading its Rust.
- The guard `Core/FieldTable.lean` refuses a proof that names a field of a generated struct that
  `fields.toml` does not list, so each input struct needs a section there.
- Do not derive `Clone` or `Debug` on an input: the extractor generates both, the second as an
  opaque `fmt`. `Arbitrary` is cfg-gated and not extracted.
- Claims of the shape "this call never panics and returns what it should" are what `wp` states
  directly. Claims about a crash or a storage world still need the interface statements of
  `Proofs/Interface`: a claim function cannot name an arbitrary crash point.

## Limits of this pilot

- The extraction here ran on macOS. The pinned nightly's `std` has no MIR for the pthread mutex
  drop, which Linux does not need (futex mutex), so `targets.toml` needs three more destructors
  there. That edit is not committed. The checked-in `Extracted/` is therefore a macOS
  regeneration: run `extractor/extract.sh` on Linux and commit the result before `check.sh`.
- The claims do not run under the differential suite or the mutation stage.
- Three claims about one pure function show the mechanism, not that it scales to the storage
  headlines.
