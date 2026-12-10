# Merkle proofs and keyless QMDB operations, proved in Lean

Production verifies every range of a Merkle structure (MMR or MMB), a single element included,
with [`range_root`](../../storage/src/merkle/proof/range.rs), and multi-proofs with
[`multi_root`](../../storage/src/merkle/proof/multi.rs). The single-element claims are stated
over `root_digest` in [`element.rs`](../../storage/src/merkle/proof/element.rs), which lays the
proof out as range verification does (`single_layout` of `range.rs`), rebuilds the peak that holds the element (`reconstruct`), bags
the peak list as `Hasher::root_with_folded_peaks` does (`fold_peaks`; `root_folded` does all
three) and commits the leaf count and inactive peaks (`commit`). Production writes every keyless QMDB operation through
[`frame.rs`](../../storage/src/qmdb/operation/frame.rs). The claims run these functions; how they
are proved is in [`verification/README.md`](../README.md).

## What an auditor reads

The Merkle claims live in [`storage/src/merkle/formal`](../../storage/src/merkle/formal), the
keyless claims in [`storage/src/qmdb/formal`](../../storage/src/qmdb/formal). Both are compiled
only with the `fuzzing` feature. Each follows the layout of
[`verification/README.md`](../README.md#layout-of-a-formal-module).

| File | Holds | Review |
| --- | --- | --- |
| [`merkle/formal/claims.rs`](../../storage/src/merkle/formal/claims.rs) | The Merkle claims, each over a `Nodes` and one input. | All of it. |
| [`merkle/formal/claims/inputs.rs`](../../storage/src/merkle/formal/claims/inputs.rs) | One input struct per Merkle claim: the trusted peak, structure or location, and the adversary's openings and proofs. | All of it. |
| [`merkle/formal/claims/terms.rs`](../../storage/src/merkle/formal/claims/terms.rs) | Strict order (`descends`), what a collision is (`Collision`, `is_collision`), which leaves a claim selects (`fills`, `selects`) and the layout of a structure with one peak (`one_peak`). Byte equality (`bytes_eq`, `same`) is the shared [`formal_hash`](../../cryptography/src/formal/environment.rs). | All of it. |
| [`merkle/formal/attacker.rs`](../../storage/src/merkle/formal/attacker.rs) | What the adversary sends: a peak opening (`PeakOpening`), the size and digests of a proof (`Proof`), and single-element, range and multi-proofs (`Opening`, `RangeProof`, `MultiProof`). | All of it. |
| [`merkle/formal/environment/model.rs`](../../storage/src/merkle/formal/environment/model.rs) | The trusted shape of a peak (`Peak`) and what the model picks from the honest structure, whose digests production's `range.rs` computes from all the leaves: the honest opening of a peak's leaf (`siblings`), which takes each digest from `rebuild`, and the order by position (`sort_nodes`) of the nodes `range_root` collects. `completeness` and `multi_completeness` are stated over it. | All of it. |
| [`merkle/formal/environment/extract.rs`](../../storage/src/merkle/formal/environment/extract.rs) | The searches that find the collisions the claims report. Where two proofs take the same steps, production's own code runs both at once over `Pair`, whose hash operations record the collision. | None: a claim returns `true` only if `is_collision` accepts what they find. |
| [`merkle/formal/fuzz.rs`](../../storage/src/merkle/formal/fuzz.rs) | `Claim` and `check`, which run any Merkle claim on production's structures; builders of claim inputs from production's proofs and honest structures (`range_proof`, `opening`, `multi_proof`, `honest_peak`, `honest_opening`, `range_claims`, `multi_binding_claim`, `multi_completeness_claim`); `multi_completeness_applies`; and the comparisons `check_range_verifier` and `check_multi_verifier`. Not extracted. | As tests. |
| [`merkle/formal/tests.rs`](../../storage/src/merkle/formal/tests.rs) | Tests that run `multi_completeness` on production's MMR and MMB. | As tests. |
| [`qmdb/formal/claims.rs`](../../storage/src/qmdb/formal/claims.rs) | The keyless claims, each over one input, after a `Nodes` for the binding claims. | All of it. |
| [`qmdb/formal/claims/inputs.rs`](../../storage/src/qmdb/formal/claims/inputs.rs) | An operation given by the encodings of its parts (`Operation`, production's `frame::Keyless` over bytes), and one input struct per keyless claim. | All of it. |
| [`qmdb/formal/claims/terms.rs`](../../storage/src/qmdb/formal/claims/terms.rs) | When two operations are the same (`same_operation`) and when two commits show a value codec that is not prefix-free (`prefix_conflict`). | All of it. |
| [`qmdb/formal/attacker.rs`](../../storage/src/qmdb/formal/attacker.rs) | The proofs of operations the adversary sends (`OperationProof`, `LocatedProof`), over the Merkle `Proof`. | All of it. |
| [`qmdb/formal/environment/harness.rs`](../../storage/src/qmdb/formal/environment/harness.rs) | `variable` and `fixed`, which pass an operation to `frame.rs`'s `keyless_variable` and `keyless_fixed`, the functions production's `write_operation` calls, with a `ByteSink` and with the encoding of each part as its `Part`. | Little. |
| [`qmdb/formal/fuzz.rs`](../../storage/src/qmdb/formal/fuzz.rs) | `Claim` and `check`; the claims' operations from production's (`variable_parts`, `fixed_parts`) and the builders `variable_injective_claim`, `fixed_injective_claim` and `keyless_proof_claims`; and the comparisons `encodes_variable` and `encodes_fixed`. Not extracted. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| An honest opening of a peak's leaf is accepted with the digest `rebuild` gives the peak from all the leaves. | `completeness` | Safety and liveness |
| Two openings of different elements at one location of a peak, accepted with one digest, give a collision. | `binding` | Safety |
| A single-element proof binds its location, its element and the size it claims to the root. | `root_binding` | Safety |
| Production's one-element range verification gives the root `root_digest` gives. | `single_range` | Safety |
| Range proofs bind every location they open. | `range_binding` | Safety |
| Multi-proofs bind every location they select. | `multi_binding` | Safety |
| The multi-proof that lists every node `range_root` collects from all the leaves is accepted with the root `range_root` gives. | `multi_completeness` | Safety and liveness |
| Different keyless operations have different encodings. | `variable_injective`, `fixed_injective` | Safety |
| A proof of a keyless operation binds the operation. | `value_binding` | Safety |
| A proof of the last commit binds its metadata and floor, whatever size it claims. | `commit_binding` | Safety |

The completeness claims are also liveness because they promise that production returns the
honest digest or root, not only that it rejects nothing wrong.

## What the Merkle claims assume

The Merkle claims hold for every `Nodes` whose geometry (`children`, `backward`, `peaks`) and
hash (`leaf_digest`, `node_digest`, `fold`, `commit`) return, and every digest type with
`AsRef<[u8]>`. They compare digests by their bytes (`same`), so not even that `==` is equality
is assumed. The hash is not assumed collision resistant: a binding claim that would fail returns
a `Collision`, two different inputs whose digests have the same bytes under one of `leaf_digest`,
`node_digest`, `fold` or `commit`. The claims hold for every geometry, so for every Merkle
family.

- `completeness` and `binding` run production's `opened_peaks` with the layout `one_peak` gives:
  the peak is the only one, so the proof's digests are the siblings on the path.
- In `completeness` the honest digests are what production's `rebuild` of `range.rs` gives from
  all the leaves and no sibling: the digest of the peak, and of each subtree off the path. The
  claim says that `rebuild` gives them and that `reconstruct` yields the same peak digest from
  the opening. It does not compare either with a definition outside production.
- `binding` trusts the peak's position, height and start; both openings are the adversary's.
- `root_binding`, `range_binding` and `multi_binding` trust nothing about the structure: the
  leaf counts, inactive peaks, ranges, selected locations, their indices and the digest positions
  are the adversary's. In `root_binding`, a collision `extract_root` reports lies in the
  commitment to the leaf count, in the folding of the peaks or in the opened peak.
- `single_range` relates `range_root` to `root_digest`, which lays the proof out with the same
  `single_layout` of the structure's peaks. So every claim about `root_digest` holds for
  single-element verification as production runs it.
- In `multi_completeness` the honest root and nodes are what production's `range_root` of
  `range.rs` gives from all the leaves and no digest: the root it returns for the range of every
  location and the nodes it collects, which are every node of every peak. The claim says that
  `multi_root` yields the same root from those nodes. It does not compare either with a
  definition outside production.
- `multi_completeness` lists every node of the structure, not only the witnesses
  `multi_proof_positions` selects, so it shows that `multi.rs` rejects no honest proof. It
  returns `true` unchecked if the sorted honest positions do not ascend strictly, or if
  `range_root` reports `InvalidSize` or `InvalidProof`: the peaks do not tile the leaves, or the
  honest root does not exist. The fuzzer asserts with `multi_completeness_applies` that none of
  these happens on production's MMR and MMB. Any other error of `range_root` fails the claim.
- The claims exclude proofs with `usize::MAX` digests or elements and structures of more than
  `usize::MAX / 4` leaves, which cannot exist in memory.

## The encoding of keyless operations

`frame.rs` writes the tag, then the parts, each by its own codec (`Part`) to a `Sink`. The tags
of all five operation kinds are defined there, and a compile-time assertion checks that they
differ. `variable_injective` and `fixed_injective` assume nothing about the codecs of values and
floors. The one exception `variable_injective` allows, two commits whose metadata encodings are
one a proper prefix of the other, shows that the value codec is not prefix-free, as a failed
binding claim shows a hash collision. The claims exclude parts longer than `usize::MAX / 4`
bytes, which cannot exist in memory.

## What a proof of a keyless operation binds

A keyless database's root is the Merkle root over its encoded operations, hashed as
`qmdb::hasher` does, and a single-operation `verify` runs `range_root`, which `single_range`
ties to `root_digest`. `value_binding` and `commit_binding` combine root binding with the
injectivity of the variable encoding. Both proofs are the adversary's, including the sizes they
claim. For proofs of the last commit at different locations, `extract_root` finds the
collision in the root's commitment to the size.

## How the Rust ties to production

- `FamilyNodes` in `proof.rs` gives the verifiers their geometry and hash: the family's
  `children` and `peaks`, and the hasher's
  `leaf_digest`, `node_digest`, `fold` and `root_with_folded_peaks` (for `commit`, with one
  folded peak).
- `check_range_verifier` checks that production's `verify_range_inclusion` accepts a proof
  exactly when `range_root` gives the root.
- `check_multi_verifier` checks that production's `verify_multi_inclusion` accepts exactly when
  `multi_root` gives the root over the digest positions `multi_proof_positions` reads.
- `encodes_variable` and `encodes_fixed` check that production's `encode` writes the bytes
  the harness renders.

## Fuzzing

Each formal module's `fuzz.rs` has a `Claim` enum with one variant per input struct, and
`check`, which runs the claim on production's nodes. The fuzz targets build the inputs from
production's structures and proofs and from the adversary's changes to them.

`range_claims` takes the leaves of an MMR or MMB, the honest range proof of some of its
elements and an adversarial range proof. It gives `range_binding` at every location both ranges
hold, and `single_range` and `root_binding` (of the proof with itself) for each proof of one
element. When the honest proof is of one element, it finds the peak that holds it with
`Family::peaks` (`honest_peak`) and gives `completeness` on it, and when the adversarial
proof is of one element at the same location, `binding` on that peak and `root_binding` on the
two proofs.

The fuzz target `proofs_malleability` checks, for every single element and for one longer range
of every structure it builds, under every bagging and inactive-peak count it supports, that
production accepts the honest proof, that `check_range_verifier` agrees on both proofs, and that
every claim of `range_claims` holds. The adversary's proof is the honest proof, the honest proof
with an element changed, the proof with its inactive peaks changed, or a byte-mutated proof, and
the target asserts that production accepts only the honest one. For multi-proofs it checks
`multi_completeness` (`multi_completeness_claim`) where `multi_completeness_applies`;
`check_multi_verifier` on the honest proof, which production must accept, on locations that
repeat or descend, which production must reject, and on mutated proofs; and `multi_binding`
(`multi_binding_claim`) at every selected location, against the proof with that element
changed, a proof of that location alone and each mutated proof.

The fuzz target `qmdb_keyless_operations` checks `encodes_variable`, `encodes_fixed`,
`variable_injective` and `fixed_injective` on every pair of its operations, and
`value_binding` and `commit_binding` (`keyless_proof_claims`) on single-operation proofs from
the database against an operation that differs from the proved one.

With SHA-256, a failed claim would exhibit a SHA-256 collision; a failed comparison would be a
divergence between the proved reconstruction and the rest of the verifier.

## What is not proved

| Gap | Why |
| --- | --- |
| `FamilyNodes`, the production `Nodes`. | The claims hold for every `Nodes` whose functions return. |
| The geometry: that the family's peaks and children are those of the structure. | Binding holds whatever peaks and children the geometry gives: `single_layout` lays the proof out from them. The fuzzer's comparison of production's verdict with `range_root` covers it. |
| `Hasher`'s byte encodings. | A collision the claims report is of `leaf_digest`, `node_digest`, `fold` or `commit`; with the standard encodings, which prefix positions and commit the leaf count, each is a collision of the underlying hash. |
| That production accepts the honest single-element or range proof under the honest root. | No claim states completeness at the root for range proofs. The fuzzer checks it for every element and a longer range. |
| That the witnesses `multi_proof_positions` selects suffice, and that the proof `verify_multi_inclusion` builds from them is accepted. | `multi_completeness` lists every node. The fuzzer checks it on production's structures. |
| Range verification that collects the proof's nodes. | The binding claims and `single_range` run `range_root` with `collect` false. `multi_completeness` reads what it collects only for the range of every location with no digest. |
| The glue in `proof.rs` around `range_root` and `multi_root`. | It is not extracted; `check_range_verifier` and `check_multi_verifier` compare it with the proved reconstruction. |
| The peak lookup in `honest_peak`. | The claims hold for every peak, so a wrong lookup only makes the check weaker. |
| The codecs of values and floors, and `Operation::encode`. | The keyless claims assume nothing about the codecs; the fuzzer checks that `encode` writes the bytes the harness renders. |
| That a keyless database's root and proofs are built over its operations' variable encodings. | The database is not extracted; the fuzzer runs the binding claims on its proofs. |

## Running it

```sh
verification/merkle/check.sh   # fuzzing of the claims, reproducible extraction, Lean proofs
```

Beyond `prove.sh merkle`, it builds the crate and runs the fuzz targets `proofs_malleability` and
`qmdb_keyless_operations` (`FUZZ_SECONDS` each, 60 by default) in the background while the
extraction and the Lean build run. For a quick loop on the proofs,
`FAST=1 verification/merkle/check.sh CommonwareMerkle.Claims` skips the fuzz targets and builds
only the named Lean targets. Run the full script before each commit.

`verification/extract.sh merkle` regenerates `lean/CommonwareMerkle/Gen` after a change to the
files under proof or under `formal/`; commit the result.
