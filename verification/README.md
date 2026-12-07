# Formal verification

Each target proves claims about production Rust in Lean, the same way: the claims are Rust
functions that return `true`, in a `formal` module beside the code under proof; a crate here
compiles that code and the module unchanged; Charon and Aeneas extract it to Lean; and Lean proves
that every claim returns `true` on every input.

| Directory | What it holds |
| --- | --- |
| [`lean/`](lean) | What every target shares: `#check_claims` (`Check.lean`, trusted), the result-monad prelude every extraction includes (`Prelude.lean`, trusted), lemmas about programs that return (`Result.lean`), and `#claim_coverage` for the coverage report (`Coverage.lean`). |
| [`merkle/`](merkle/README.md) | Merkle proofs, and the encoding and binding of QMDB keyless operations, which are stated over Merkle proofs. |
| [`qmdb/`](qmdb/README.md) | QMDB's floor walk, index chains and exclusion proofs. |
| [`sake/`](sake/README.md) | The SAKE handshake against a Dolev-Yao attacker. |
| [`coding/`](coding/README.md) | The commitment and decode guarantees of the Reed-Solomon coding scheme, for every hash, vector commitment and MDS code. |
| [`reed_solomon/`](reed_solomon/README.md) | The Reed-Solomon codec over GF(2^16): its field arithmetic, transforms, and MDS recovery of both rates on shards of one field element. |
| [`coverage/`](coverage) | Which public entrypoints reach proved functions, for every target. |

A target `T` has the crate `T/Cargo.toml` and `T/src/lib.rs`, the Lean package `T/lean` (library
`CommonwareT`, its extraction in `Gen/`, its proofs, `Holds.lean` with one `<claim>.holds` theorem
per claim, and a root file whose `#check_claims` lists the claims), and `T/check.sh`, which runs
the target's Rust checks and then `prove.sh T`.

- `extract.sh T` extracts target `T` with the pinned Charon and Aeneas.
- `prove.sh T [LAKE_TARGET...]` extracts again, fails if the committed extraction differs, and
  builds the Lean, failing on an error or `sorry`.

The trusted base of every target is Charon, Aeneas and its Lean library, Lean, and
`lean/CommonwareVerification/{Check,Prelude}.lean`. Everything else in Lean is checked proof.

## Layout of a formal module

Aeneas names every extracted function after its module path (`formal.model.terms.commit`), so a
formal module's files are also how the proofs name what they prove. Every formal module follows
the same rules, which `just check-formal-layout` checks:

1. `formal.rs` sits beside the code under proof and declares the files of `formal/`.
2. The files of `formal/` are named for their role:

   | File | Holds | Review |
   | --- | --- | --- |
   | `claims.rs` (required) | The claims, and in a nested `terms` module what they are stated in. | All of it. |
   | `model.rs` | What the claims run on or compare with that production does not compute: symbolic instances, honest structures, reference definitions. | All of it: these are the assumptions. |
   | `harness.rs` | Plumbing that runs production's code for the claims, adding no assumption. | Little. |
   | `tests.rs` | Tests that run the claims on production. | As tests. |
   | `fuzz.rs` | Glue that runs the claims under a fuzzer. | As tests. |

3. A file that outgrows itself becomes a directory of the same name beside it, whose files are
   named for what they hold: `model.rs` declares `model/terms.rs` and `model/trace.rs`, never
   `model_terms.rs`.
4. Every file is declared by its parent as `#[path = "<parent>/<name>.rs"] mod <name>;`, so its
   name is its module's name. The verification crates include `formal.rs` through `#[path]`,
   which is why every declaration needs one.
5. Names are snake_case.
