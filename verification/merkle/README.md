# Single-element Merkle proof verification, proved in Lean

Production verifies one element of a Merkle structure (MMR or MMB) by rebuilding the digest of
the peak that holds it, in [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs),
and then bagging the peaks into a root. `Proof::verify_element_inclusion` (and every
single-element range verification that does not collect nodes) runs that file.

The claims about it, Rust functions with hax contracts, sit beside it in
[`storage/src/merkle/proof/element_spec.rs`](../../storage/src/merkle/proof/element_spec.rs),
together with the tests that run them against production's MMR and MMB with SHA-256. This crate
compiles both files unchanged through `#[path]`, and Lean proves the contracts that Aeneas
generates.

## What an auditor reads

Only Rust:

- [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs): the code
  under proof (`reconstruct`, `peak_digest`).
- [`storage/src/merkle/proof/element_spec.rs`](../../storage/src/merkle/proof/element_spec.rs):
  the assumptions and the claims.
  - `lawful`: `children`, `leaf_digest` and `node_digest` return, and `==` on digests is
    equality.
  - `subtree` and `siblings`: the honest peak digest and the honest opening, by the same
    geometry as production.
  - `completeness`: for a structure whose leaf at location `i` holds `elements[i]`, every peak
    of `2^height` leaves (height < 64) among them at any position and start location, and every
    leaf of that peak, the honest opening is accepted by `peak_digest` and yields the honest
    peak digest.
  - `binding`: two openings of different elements at the same location of a peak, both chosen
    by the adversary, that `peak_digest` accepts with the same digest yield a hash collision.
    `extract` finds it by walking both openings and returning the lowest leaf or node where
    the digests agree on different inputs; `is_collision` checks it. Nothing is assumed about
    the hash beyond `lawful`. The peak's position, height and start are trusted.

  Both claims hold for every `Nodes::children`, so for every family's geometry, and for every
  digest type.

Each claim is a function that must return `true` whenever its `requires` holds. Lean proves the
generated `completeness.spec` and `binding.spec` in
[`lean/CommonwareMerkle.lean`](lean/CommonwareMerkle.lean), and `#print axioms` checks that only
`propext`, `Classical.choice` and `Quot.sound` are used. The rest of the Lean is checked proof
and needs no review. The trusted base is Charon, Aeneas and its Lean library (the translation of
Rust and its standard library), the interpretation of hax's `Prop` constructors in
[`lean/CommonwareMerkle/Hax.lean`](lean/CommonwareMerkle/Hax.lean) (about 15 lines), and Lean.

## Fuzzing

With the `fuzzing` feature, `commonware_storage::merkle::check_element_claims` runs both claims
on a whole MMR or MMB: it finds the peak that holds a location with `Family::peaks` and calls
`completeness` and `binding` for it, the latter against the honest opening. The fuzz target `proofs_malleability` calls it for every
leaf of every structure it builds, with the original and each mutated proof's digests as the
adversarial opening. The peak lookup in `check_element_claims` is test glue and not proved; the
claims hold for every peak, so a wrong lookup can only make the check weaker. With SHA-256, a
`false` from `binding` would exhibit a SHA-256 collision.

## Not covered

- Peak selection and bagging: the blueprint, `Hasher::root` and the root comparison, and the
  choice of the peak that holds the location. The tests in `element_spec.rs` check that the spec's
  peak digests are production's peak nodes for MMR and MMB, and that in a single-peak MMR its
  opening is production's proof.
- `Hasher`'s byte encodings of leaf and node inputs. A collision `extract` reports is a
  collision of `leaf_digest` or `node_digest` at one position; with those encodings it is a
  collision of the underlying hash.
- Range and multi-element proofs, and single-element verification that collects nodes.

## Running

The pins are the same as `lean-example`: hax `0d2f66ed`, Charon `nightly-2026.10.31`, Aeneas
`build-2b9e3ea` (installed by `cargo hax tools install`), Rust `nightly-2026-09-17` for Charon,
and Lean `v4.36.0-rc2` with Aeneas `8f4466db`.

```sh
verification/merkle/check.sh   # storage spec tests, reproducible extraction, Lean proofs
```

`lean/extract.sh` regenerates `lean/CommonwareMerkle/Gen` after a change to `element.rs` or
`element_spec.rs`; commit the result.
