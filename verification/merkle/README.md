# Single-element Merkle proof verification, proved in Lean

Production verifies one element of a Merkle structure (MMR or MMB) by rebuilding the digest of
the peak that holds it, in [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs),
and then bagging the peaks into a root. `Proof::verify_element_inclusion` (and every
single-element range verification that does not collect nodes) runs that file.

This crate compiles `element.rs` unchanged through `#[path]`, states what should hold about it
as Rust functions with hax contracts, and Lean proves the contracts that Aeneas generates.

## What an auditor reads

Only Rust:

- [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs): the code
  under proof (`reconstruct`, `peak_digest`).
- [`src/lib.rs`](src/lib.rs): the assumptions and the claims.
  - `lawful`: `children`, `leaf_digest` and `node_digest` return, and `==` on digests is
    equality.
  - `ideal` (soundness only): at a given position, a leaf digest determines the element and a
    node digest determines both children. This is the ideal-hash model; no collision is
    extracted.
  - `subtree` and `siblings`: the honest peak digest and the honest opening, by the same
    geometry as production.
  - `completeness`: for every peak of `2^height` leaves (height < 64) at any position and start
    location, and every leaf, the honest opening is accepted by `peak_digest` and yields the
    honest peak digest.
  - `soundness`: any opening (adversarial `location`, `element` and sibling list) that
    `peak_digest` accepts with the honest peak digest has `location` inside the peak and
    `element` equal to the stored one.

  Both claims hold for every `Nodes::children`, so for every family's geometry, and for every
  digest type.

Each claim is a function that must return `true` whenever its `requires` holds. Lean proves the
generated `completeness.spec` and `soundness.spec` in
[`lean/CommonwareMerkle.lean`](lean/CommonwareMerkle.lean), and `#print axioms` checks that only
`propext`, `Classical.choice` and `Quot.sound` are used. The rest of the Lean is checked proof
and needs no review. The trusted base is Charon, Aeneas and its Lean library (the translation of
Rust and its standard library), the interpretation of hax's `Prop` constructors in
[`lean/CommonwareMerkle/Hax.lean`](lean/CommonwareMerkle/Hax.lean) (about 15 lines), and Lean.

## Not covered

- Peak selection and bagging: the blueprint, `Hasher::root` and the root comparison, and the
  choice of the peak that holds the location. The Rust tests check against production MMRs that
  the spec's peak is production's node and its opening is production's proof.
- The hash itself (ideal for soundness), and `Hasher`'s byte encodings of leaf and node inputs.
- Range and multi-element proofs, and single-element verification that collects nodes.

## Running

The pins are the same as `lean-example`: hax `0d2f66ed`, Charon `nightly-2026.10.31`, Aeneas
`build-2b9e3ea` (installed by `cargo hax tools install`), Rust `nightly-2026-09-17` for Charon,
and Lean `v4.36.0-rc2` with Aeneas `8f4466db`.

```sh
verification/merkle/check.sh   # Rust tests, reproducible extraction, Lean proofs
```

`lean/extract.sh` regenerates `lean/CommonwareMerkle/Gen` after a change to `element.rs` or
`src/lib.rs`; commit the result.
