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
| [`reed_solomon/`](reed_solomon/README.md) | The Reed-Solomon codec over GF(2^16): its field arithmetic and the engine primitives built on it. |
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
