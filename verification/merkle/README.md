# Single-element Merkle proof verification, proved in Lean

Production verifies one element of a Merkle structure (MMR or MMB) with
[`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs):
`root_digest` takes the proof's layout from the family's geometry, rebuilds the peak that holds
the element (`reconstruct`), bags the peak list as `Hasher::root_with_folded_peaks` does
(`fold_peaks`) and commits the leaf count and inactive peaks (`commit`). `Proof::verify_element_inclusion`
(and every single-element verification that does not collect nodes) runs that file.

The claims about it, Rust functions with hax contracts, sit beside it in
[`storage/src/merkle/proof/element_spec.rs`](../../storage/src/merkle/proof/element_spec.rs),
together with the tests that run them against production's MMR and MMB with SHA-256. This crate
compiles both files unchanged through `#[path]`, and Lean proves the contracts that Aeneas
generates.

## What an auditor reads

Only Rust:

- [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs): the code
  under proof.
- [`storage/src/merkle/proof/element_spec.rs`](../../storage/src/merkle/proof/element_spec.rs):
  the assumption and the claims.
  - `lawful`: the geometry (`children`, `layout`, `backward`) and the hash (`leaf_digest`,
    `node_digest`, `fold`, `commit`) return, and `==` on digests is equality. Nothing else is
    assumed; in particular the hash is not assumed collision resistant.
  - `subtree` and `siblings`: the honest peak digest and the honest opening, by the same
    geometry as production.
  - `completeness`: for a structure whose leaf at location `i` holds `elements[i]`, every peak
    of `2^height` leaves (height < 64) among them at any position and start location, and every
    leaf of that peak, the honest opening is accepted by `peak_digest` and yields the honest
    peak digest.
  - `binding`: two openings of different elements at the same location of a peak, both chosen
    by the adversary, that `peak_digest` accepts with the same digest yield a hash collision,
    which `extract` finds and `is_collision` checks. The peak's position, height and start are
    trusted.
  - `root_binding`: two single-element proofs of different elements at the same location that
    production's `root_digest` accepts with the same root yield a hash collision, which
    `extract_root` finds: in the commitment to the leaf count, in the folding of the peaks, or
    in the opened peak. Both proofs are the adversary's, including the leaf count and the
    inactive peaks each claims, so the claim holds whatever size the verifier is told: nothing
    about the structure is trusted. It excludes proofs with `usize::MAX` digests, which cannot
    exist in memory.

  The claims hold for every geometry and every digest type, so for every Merkle family.

Each claim is a function that must return `true` whenever its `requires` holds. Lean proves the
generated `completeness.spec`, `binding.spec` and `root_binding.spec` in
[`lean/CommonwareMerkle.lean`](lean/CommonwareMerkle.lean), and `#print axioms` checks that only
`propext`, `Classical.choice` and `Quot.sound` are used. The rest of the Lean is checked proof
and needs no review. The trusted base is Charon, Aeneas and its Lean library (the translation of
Rust and its standard library), the interpretation of hax's `Prop` constructors in
[`lean/CommonwareMerkle/Hax.lean`](lean/CommonwareMerkle/Hax.lean) (about 15 lines), and Lean.

## How the Rust ties to production

- `FamilyNodes` in `proof.rs` gives `element.rs` its geometry and hash: the family's
  `children`, the layout of the proof's digests from `Blueprint`, and the hasher's
  `leaf_digest`, `node_digest`, `fold` and `root_with_folded_peaks` (for `commit`, with one
  folded peak). It is outside the proof; `lawful` is all the proof needs of it.
- The tests in `element_spec.rs` check that `root_digest` returns exactly what the general range
  reconstruction returns, result or error, for honest and tampered proofs of every leaf of MMRs
  and MMBs of 1 to 24 leaves, both baggings and every inactive-peak count; that the spec's peaks
  are production's nodes; and that the claims hold on those structures. A weak test hash checks
  that `extract` and `extract_root` find real leaf and commitment collisions.

## Fuzzing

With the `fuzzing` feature, `commonware_storage::merkle::check_element_claims` runs the claims
on a whole MMR or MMB: `completeness` and `binding` on the peak that holds a location (found
with `Family::peaks`) and `root_binding` on the honest proof against an adversarial proof, with
the leaf count and inactive peaks each claims. The fuzz target `proofs_malleability` calls it for
every leaf of every structure it builds, with a different element and the original and each
mutated proof as the adversary's. With SHA-256, a `false` would exhibit a SHA-256 collision.

## Not covered

- The geometry: that `Blueprint` lays out a family's proof and its peaks correctly. Binding does
  not depend on it; it only needs the layout to be a function of the leaf count, the inactive
  peaks and the location. The differential tests cover it.
- The honest root: there is no completeness claim at the root level. The differential tests
  compare `root_digest` with the range reconstruction, which other tests compare with the root.
- `Hasher`'s byte encodings. A collision `extract_root` reports is a collision of
  `leaf_digest`, `node_digest`, `fold` or `commit`; with the standard encodings, which prefix
  positions and commit the leaf count, each is a collision of the underlying hash.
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
