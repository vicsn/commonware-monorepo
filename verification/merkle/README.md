# Single-element Merkle proof verification, proved in Lean

Production verifies every range of a Merkle structure (MMR or MMB), a single element included,
with [`storage/src/merkle/proof/range.rs`](../../storage/src/merkle/proof/range.rs), and
multi-proofs with [`storage/src/merkle/proof/multi.rs`](../../storage/src/merkle/proof/multi.rs).
The claims about single-element verification are stated over `root_digest` in
[`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs), which takes
the proof's layout from the geometry, rebuilds the peak that holds the element
(`reconstruct`), bags the peak list as `Hasher::root_with_folded_peaks` does (`fold_peaks`) and
commits the leaf count and inactive peaks (`commit`). The claim `single_range` ties it to
production: `range_root` accepts a one-element proof only with the root `root_digest` gives
over `Ranged`, whose layout is `range.rs`'s `single_layout`.

Everything added to verify it lives in one module at the top of the Merkle component,
[`storage/src/merkle/formal.rs`](../../storage/src/merkle/formal.rs), compiled only with the
`fuzzing` feature, and split by how much review each part needs:

- [`formal/claims.rs`](../../storage/src/merkle/formal/claims.rs): the claims, and in its `terms`
  module what they are stated in (what a collision is, byte equality, strict order). An auditor
  reads all of it.
- [`formal/model.rs`](../../storage/src/merkle/formal/model.rs): the honest structure, which
  production computes in code that is not extracted. The completeness claims are stated over it,
  so an auditor reads it too.
- [`formal/harness.rs`](../../storage/src/merkle/formal/harness.rs): production's code run for the
  claims (`Ranged` and `peak_digest`). The claims hold for every implementation of `Nodes`, so it
  needs little review.
- [`formal/extract.rs`](../../storage/src/merkle/formal/extract.rs): the searches that find the
  collisions the claims report. They need no review: a claim returns `true` only if
  `is_collision` accepts what they find.
- [`formal/fuzz.rs`](../../storage/src/merkle/formal/fuzz.rs): `check_range_claims`, the glue
  that runs the claims on production's structures for the fuzzer. It is not extracted.

This crate compiles these files unchanged through `#[path]`,
Lean proves that each claim returns `true`, and the fuzz target `proofs_malleability` runs
the claims on production's MMR and MMB.

## What an auditor reads

Only Rust:

- [`storage/src/merkle/proof/element.rs`](../../storage/src/merkle/proof/element.rs): the code
  under proof.
- [`formal/model.rs`](../../storage/src/merkle/formal/model.rs): the honest structure, and
  [`formal/claims.rs`](../../storage/src/merkle/formal/claims.rs): the claims and what a collision
  is.
  - `subtree` and `siblings`: the honest peak digest and the honest opening, by the same
    geometry as production. `peak_digest` runs production's `reconstruct` on one peak.
  - `Collision` and `is_collision`: two different inputs that one of `leaf_digest`,
    `node_digest`, `fold` or `commit` maps to the same digest.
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
  - `in_range`: a proof that `root_digest` accepts is for a location below the leaf count it
    claims. `root_digest` checks this itself, so it holds for every geometry.
  - `size_binding`: two proofs at the same location, of any elements, that `root_digest`
    accepts with the same root but that claim different leaf counts or inactive peaks yield a
    collision of `commit`. The root commits to the size.
  - `range_binding`: two range proofs whose ranges both hold a location, that give different
    elements there and that production's `range_root` accepts with the same root, yield a hash
    collision, which `extract_range` finds. Both proofs are the adversary's, including their
    ranges, leaf counts and inactive peaks. `range_root` runs
    [`range.rs`](../../storage/src/merkle/proof/range.rs), the reconstruction production's
    `verify_range_inclusion` uses, so this binds every location that a range or
    single-element proof opens.
  - `single_range`: a range proof of one element that production's `range_root` accepts gives
    the same root under `root_digest` over `Ranged`, the nodes whose layout is production's
    `single_layout`. Every claim above about `root_digest` holds for every `Nodes`, `Ranged`
    included, so it holds for single-element verification as production runs it.
  - `multi_binding`: two multi-proofs that both select a location, that give different
    elements there and that production's `multi_root` accepts with the same root, yield a hash
    collision, which `extract_multi` finds. Both proofs are the adversary's, including their
    selected locations, digest positions, leaf counts and inactive peaks. `multi_root` runs
    [`multi.rs`](../../storage/src/merkle/proof/multi.rs), the reconstruction production's
    `verify_multi_inclusion` uses.
  - `multi_rejects`: `multi_root` rejects every multi-proof that selects nothing, that does not
    give one element for each selected location and one digest for each position, or whose
    locations or positions are not strictly ascending, so no location repeats or is out of
    order. `multi_binding` finds a location in the sorted list, which is sound only because of
    this; the claim states it, so reintroducing duplicate locations fails the Lean build, not
    only a test. `descends` in `claims.rs`, which the claim uses to say "not strictly ascending",
    is written independently of `multi.rs`'s `ascending`.
  - `multi_completeness`: for a structure whose leaf at each location holds `elements[i]`, and any
    strictly ascending set of locations with their elements, `multi_root` accepts a proof that
    lists every node of the structure with its honest digest, by position and in ascending order,
    and gives the honest root: the one `fold_peaks` and `commit` make of the honest peak
    digests. `nodes_of` and `peak_nodes` in `model.rs` list the honest nodes and `sort_nodes`
    orders them by position; the claim returns `true` unchecked if the sorted positions do not
    ascend strictly, if the peaks do not tile the leaves, or if the honest root does not exist,
    and the fuzzer asserts that it applies to production's MMR and MMB. Listing every node, not
    only the witnesses `multi_proof_positions` selects, shows that `multi.rs` rejects no honest
    proof; that the selected witnesses suffice is checked by the fuzzer, not proved. The claim
    excludes structures of more than `usize::MAX / 4` leaves.
What is proved follows from one rule: **every function of `formal::claims` returns `true` on
every input, for every implementation of its traits whose functions return.** The traits are
`Nodes`, whose geometry (`children`, `layout`, `backward`) and hash (`leaf_digest`,
`node_digest`, `fold`, `commit`) must return, and `AsRef<[u8]>` on digests. Nothing else is
assumed: the claims compare digests by their bytes (`same`), so not even that `==` is equality,
and a collision is two different inputs whose digests have the same bytes. In particular the
hash is not assumed collision resistant. The claims hold for every geometry and every digest
type, so for every Merkle family. `overlay_matches_apply` is stated over the vectors of
`harness.rs` instead of a trait (the outcome depends on what a store does with a write), so
`Plain` and `Changes` are part of its statement.

[`lean/CommonwareMerkle.lean`](lean/CommonwareMerkle.lean) applies that rule with one command,
`#check_claims commonware_verification_merkle.formal.claims`. It fails unless every definition
Aeneas extracts from `formal::claims` has a theorem stating exactly the rule for it (`claim%`),
proved with only `propext`, `Classical.choice` and `Quot.sound`. A function added to the module
without a proof therefore fails the build. The command lives in
[`verification/lean/CommonwareVerification/Check.lean`](../lean/CommonwareVerification/Check.lean),
about 70 lines of code that know nothing about Merkle structures, shared by every verification
target (see [`verification/README.md`](../README.md)); it is part of the trusted base. The rest of
the Lean is checked proof and needs no review.

The trusted base is Charon, Aeneas and its Lean library (the translation of Rust and its
standard library), `Check.lean`,
[`verification/lean/CommonwareVerification/Prelude.lean`](../lean/CommonwareVerification/Prelude.lean), which names the
library's result monad as the pinned Aeneas build expects (a few lines), and Lean.

## The encoding of keyless operations

Production writes every keyless operation through
[`storage/src/qmdb/operation/frame.rs`](../../storage/src/qmdb/operation/frame.rs): the tag, then
the parts, each written by its own codec (`Part`) to a `Sink`. The tags of all five operation kinds
are defined there. [`formal/harness.rs`](../../storage/src/qmdb/formal/harness.rs) renders an
operation from the encodings of its parts through the same functions, and
[`formal/claims.rs`](../../storage/src/qmdb/formal/claims.rs) states:

- `tags_differ`: the five tags differ, so the first byte names the kind of operation.
- `variable_injective`: two different keyless operations have different variable encodings,
  unless the metadata of two commits are encodings of which one is a proper prefix of the other.
  Nothing is assumed about the codecs of values and floors: such a pair shows that the value codec
  is not prefix-free, as a failed binding claim shows a hash collision.
- `fixed_injective`: two different keyless operations whose values and floors have the fixed
  sizes have different fixed encodings.

The claims exclude parts longer than `usize::MAX / 4` bytes, which cannot exist in memory.
`check_keyless_encoding` and `check_keyless_fixed_encoding` run the claims in the fuzz target
`qmdb_keyless_operations`, and check that production's `encode` writes the bytes the harness
renders.

## What a proof of a keyless operation binds

A keyless database's root is the Merkle root over its encoded operations, hashed as
`qmdb::hasher` does, and a single-operation `verify` runs `element.rs`. The claims combine root
binding with the injectivity of the encoding:

- `value_binding`: two keyless operations at the same location whose proofs `root_digest`
  accepts with the same root are the same operation. So if a proof verifies `Append(v)` at a
  location under a root, the operation there is `Append(v)`. Both proofs are the adversary's,
  including the sizes they claim.
- `commit_binding`: two proofs that each show a commit as the last operation (at one less than
  the leaf count the proof claims), accepted with the same root, carry the same metadata and
  floor, even if they claim different sizes. `extract_commit` finds the collision in the root's
  commitment to the size for proofs at different locations.

Otherwise the proofs give a hash collision, or the metadata of two commits show that the value
codec is not prefix-free. `check_keyless_proof` runs both claims in `qmdb_keyless_operations`, on
single-operation proofs from the database and an operation that differs from the proved one.

## Reading through a batch matches applying it

Production reads a node of a merkleized batch with `MerkleizedBatch::get_node`, falling back to
the base's `Mem::get_node` for nodes the batch does not hold (as `range_proof` does), and applies
the batch with `Mem::apply_batch`. All three run
[`storage/src/merkle/overlay.rs`](../../storage/src/merkle/overlay.rs), moved out of `batch.rs` and
`mem.rs` unchanged in behaviour so it has no dependencies: `resolve` reads the batch's records
newest first, `read` reads the base, and `replay` applies the records the base has not applied,
oldest first, writing each overwrite with `overwrite`. The maps stay behind the traits `Record`
(a record's hash map of overwrites) and `Store` (`Mem`'s `VecDeque` and `BTreeMap`).
[`formal/harness.rs`](../../storage/src/merkle/formal/harness.rs) implements both with vectors
(`Changes` and `Plain`), and [`formal/claims.rs`](../../storage/src/merkle/formal/claims.rs)
states:

- `overlay_matches_apply`: for a base `store`, the records of a batch (`ancestors`, oldest first,
  then `tip`), the first record `start` the base has not applied, and any position `pos`, reading
  the node through the batch and then the base gives the node `read` gives after `replay`,
  compared by bytes. That is $\operatorname{overlay}(M,B)[p] = \operatorname{apply}(M,B)[p]$. The
  one exception is a node the base has pruned and not pinned: the batch may still hold a digest
  for it, but applying discards it, so `read` gives nothing there.

  The claim assumes what production's records and `validate_batch` guarantee: each record's
  overwrites are distinct positions below the size before it, and its size fits in a `u64`;
  each record begins at the size the one before it ends at (`chained`); the base is at the size
  before record `start` (`at_record`); and the base holds at `pos` what the records it has
  applied wrote there, unless it pruned the node (`holds_applied`). The claim gives the last for a
  base that applied those records with `replay`, so it composes along a chain. A record's
  overwrites are written in their list's order, which is arbitrary, so the claim holds for every
  iteration order of the hash map. It excludes structures of `usize::MAX` retained nodes or more.

`check_overlay_claims` runs the claim on production's `Mem` and batch, at every position a record
writes and at up to 64 others, and asserts that its assumptions hold of them. It also compares
production directly at every position: `get_node` through the batch over the base against
`get_node` after `apply_batch`, which covers the hash map and deque behind the traits. The fuzz
target `merkle_batch_operations` calls it on every unapplied batch after each merkleize, after the
base applies the oldest batch, and after the base prunes with batches unapplied.

## How the Rust ties to production

- `FamilyNodes` in `proof.rs` gives `element.rs` its geometry and hash: the family's
  `children`, the layout of the proof's digests from `Blueprint`, and the hasher's
  `leaf_digest`, `node_digest`, `fold` and `root_with_folded_peaks` (for `commit`, with one
  folded peak). It is outside the proof, which needs only that its functions return.
- `check_range_claims` (below) checks, besides the claims, that production's
  `verify_range_inclusion` accepts a proof exactly when `range_root` gives the root, for the
  honest and the adversarial proof.

## Fuzzing

With the `fuzzing` feature, `commonware_storage::merkle::formal::check_range_claims` takes the
leaves and root of an MMR or MMB, the honest range proof of some of its elements and an
adversarial range proof. It checks that production's `Proof::verify_range_inclusion` accepts the
honest proof, and accepts each proof exactly when `range_root` gives the root, and returns
production's verdict on the adversarial proof. It runs `range_binding` at every location both
ranges hold and `single_range` and `in_range` on each proof of one element. When the honest proof
is of one element, it finds the peak that holds it with `Family::peaks` and runs `completeness`
on it, and when the adversarial proof is of one element at the same location, `binding` on that
peak and `root_binding` and `size_binding` on the two proofs. The fuzz target
`proofs_malleability` calls it for every single element and for one longer range of every
structure it builds, under every bagging and inactive-peak count it supports, with the honest
proof, the honest proof with an element changed, the proof with its inactive peaks changed and
each byte-mutated proof as the adversary's, and asserts production's verdict: only the honest
proof is accepted. With SHA-256, a failed claim would exhibit a SHA-256 collision; a failed
comparison would be a divergence between the proved reconstruction and the rest of the verifier.
The peak lookup is not proved; the claims hold for every peak, so a wrong lookup can only make the
check weaker.

`commonware_storage::merkle::formal::check_multi_verifier` runs `multi_rejects` on a multi-proof
and its locations and elements, which the adversary may repeat, reorder or truncate, and checks
that production's `Proof::verify_multi_inclusion` accepts exactly when `multi_root` gives the
root over the digest positions `multi_proof_positions` reads. That ties the glue in `proof.rs`,
which is not extracted, to the proved reconstruction. The fuzz target calls it on the honest
multi-proof, which production must accept (`multi_completeness` proves it for the proof that
lists every node, the fuzzer for the proof of `multi_proof_positions`),
on proofs with a repeated or reversed location, which production must reject, and on mutated
proofs.

## Not covered

- The geometry: that `Blueprint` lays out a family's proof and its peaks correctly. Binding does
  not depend on it; it only needs the layout to be a function of the leaf count, the inactive
  peaks and the location. The fuzzer's comparison of production's verdict with `range_root`
  covers it.
- The honest root: there is no completeness claim at the root level. The fuzzer checks that
  production accepts the honest range proof of every element and of a longer range.
- `Hasher`'s byte encodings. A collision `extract_root` reports is a collision of
  `leaf_digest`, `node_digest`, `fold` or `commit`; with the standard encodings, which prefix
  positions and commit the leaf count, each is a collision of the underlying hash.
- Range and multi-element proofs, and single-element verification that collects nodes.
- That the witnesses `multi_proof_positions` selects are enough for an honest multi-proof, and
  that the proof `Proof::verify_multi_inclusion` builds from them is accepted: `multi_completeness`
  lists every node. The fuzzer checks it on production's structures.
- The implementations of `Record` and `Store` in `batch.rs` and `mem.rs` (map lookups and
  writes, and iterating a record's overwrites), and `validate_batch`, which picks `start` by
  matching sizes and peaks. `check_overlay_claims` compares production's reads directly.
- `holds_applied` for a base that reached a record's size and peaks other than by applying the
  records before it: equal peaks over different nodes need a hash collision.
- That the batch's root and proofs are those of the applied structure; the claim is about the
  nodes they are read from.

## Running

The pins are the same as `lean-example`: Charon `nightly-2026.10.31` and Aeneas `build-2b9e3ea`
(`verification/extract.sh` reads them from `CHARON` and `AENEAS`, by default from the tool cache that
`cargo hax tools install` fills; hax itself is not used), Rust `nightly-2026-09-17` for Charon,
and Lean `v4.36.0-rc2` with the Aeneas library at `8f4466db`.

```sh
verification/merkle/check.sh   # fuzzing of the claims, reproducible extraction, Lean proofs
```

The fuzz targets run in the background while the extraction and the Lean build run. For a quick
loop on the proofs, `FAST=1 verification/merkle/check.sh CommonwareMerkle.Claims` skips the fuzz
targets and builds only the named Lean targets. Run the full script before each commit.

`verification/extract.sh merkle` regenerates `lean/CommonwareMerkle/Gen` after a change to the files under
proof or under `formal/`; commit the result.
