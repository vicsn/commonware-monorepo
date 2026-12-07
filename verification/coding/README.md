# Reed-Solomon coding scheme, proved in Lean

Production encodes, checks and decodes every `ReedSolomon<H>` shard through
[`coding/src/reed_solomon/rules.rs`](../../coding/src/reed_solomon/rules.rs): `encode`, `check` and
`decode` fix the payload layout, which shards a decode trusts, recomputes or compares, and what it
checks against the commitment, over the trait `Backend` (an erasure code, a shard hash and a vector
commitment). [`reed_solomon.rs`](../../coding/src/reed_solomon.rs) instantiates it with
`commonware_cryptography::reed_solomon` striped across the caller's `Strategy`, the scheme's hasher
`H` and `commonware_storage::bmt`, and keeps every public type and signature. This crate proves, in
Lean, what the rules guarantee. It follows [`verification/sake`](../sake/README.md): each claim is a
Rust function that returns `true`, Aeneas extracts it, and Lean proves it returns `true` on every
input.

## What an auditor reads

Only Rust. Everything added to verify the scheme lives in one module beside the rules,
[`reed_solomon/formal.rs`](../../coding/src/reed_solomon/formal.rs), compiled only for tests:

- [`rules.rs`](../../coding/src/reed_solomon/rules.rs): the code under proof, which has no imports.
  This crate compiles it unchanged.
- [`formal/claims.rs`](../../coding/src/reed_solomon/formal/claims.rs): the claims, and in its
  `terms` module what they are stated in (what a hash or commitment collision is, what breaking the
  binding of a commitment is). An auditor reads all of it.
- [`formal/model.rs`](../../coding/src/reed_solomon/formal/model.rs): the instance of `Backend` the
  claims run on, so the assumptions. An auditor reads all of it:
  - `Hash`: any function from bytes to a 32-byte digest. It is not assumed collision resistant.
  - `Commitment`: any vector commitment over digests (production's BMT is one). Nothing is assumed:
    not that an honest opening verifies, not that a root binds its digests.
  - `Model::words`: the erasure code as a table of codewords of `n` shards of one width. Encoding
    originals returns the recovery shards of the first codeword that starts with them; recovering
    from `k` shards returns the first codeword through them; both fail without one.
  - `mds`: a decidable check that the table is maximum distance separable (two codewords that agree
    on `k` positions are equal). Every claim about the code takes it as a premise.
- [`formal/harness.rs`](../../coding/src/reed_solomon/formal/harness.rs): plumbing that checks lists
  of shards for the claims. It adds no assumption.

## The algebraic assumption

The proofs do not depend on the Reed-Solomon algebra (that `commonware_cryptography::reed_solomon`
is a correct MDS code is proved separately). They hold for every table of codewords that passes
`mds`. The assumption that connects them to production is: **production's codec behaves as a
lookup in such a table**, namely for each shard width it is a systematic code over
`GF(2^16)^(w/2)` in which `k` positions determine a codeword and every `k` values lie on one, its
`encode` returns the recovery shards of the codeword with the given originals, and its `recover` returns the codeword through the
given `k` shards. Reed-Solomon has these properties; every run of production's codec is then a run on
the table of the codewords it touches. The tests check it on production's codec (below).

A symbolic instance (free terms) cannot model this: a code whose `k` positions determine `n` shards
needs an equational theory, and a malicious encoder commits to `n` values on no codeword. The table
keeps the trusted statement to one decidable predicate on concrete data.

## What is proved

Every claim takes a valid configuration (`0 < min < total`). "Collision" means one the claim names
and checks itself: two different shards with one digest (`hash_collision`), two different digest
vectors with one commitment (`root_collision`), or an opening that verifies a digest other than the
committed one at a position (`binding_broken`, `check_binds`). The commitment's own completeness is
named the same way (`opens`, `unopened`).

| Property | Claim | Kind |
| --- | --- | --- |
| C1. Completeness: every shard `encode` returns is at its own index and passes `check` there with its own bytes, digest, commitment and index, unless the commitment rejects the opening it made | `encoded_shards_check` | Safety |
| C2. Correctness: any `min` or more distinct shards of an encoding, checked against its commitment, in any order, decode to the data | `encoded_shards_decode` | Safety and liveness |
| C3. Agreement: two sets of shards checked against one commitment never decode to different data, unless the encodings of the two results collide | `decodes_agree` | Safety |
| C3'. All or nothing: if one set checked against a commitment decodes to some data, every set of `min` or more distinct shards checked against it decodes to that data, unless one of its shards breaks the binding to that data's encoding | `decoding_is_all_or_nothing` | Safety and liveness |
| C4. Unique commitments: if shards checked against a commitment decode to some data, the commitment is the one `encode` returns for that data, unless the commitment has no opening for a position of that encoding | `decode_commits_canonically` | Safety |
| C5. Malicious encoder: if an encoder commits to any `total` values and hands out their openings, a successful decode of any of them returns data whose encoding is exactly those values, unless they collide; so a commitment to anything else fails, with every original present (re-encode and compare) or not (reconstruct and rebuild the root) | `forged_codeword_fails` | Safety |
| C6. Commitment binding: decode under a commitment rejects every set holding a shard checked against another commitment; if all were, the error is `CommitmentMismatch` unless the first shard is wider than any encoding | `decode_rejects_other_commitments` | Safety |
| C7. Check binding: two shards that pass `check` at one index against one commitment are equal, unless the commitment opens that index to two digests or the shards collide | `check_binds` | Safety |
| C8. Order independence: decoding a list of checked shards and any reordering of it both return the same data or both fail (no premise beyond the configuration) | `decode_ignores_order` | Safety |
| C9. Duplicate rejection: a repeated index makes decode fail, so no shard counts twice; when every shard passes the per-shard checks that come first, the error is `DuplicateIndex` of a repeated index | `decode_rejects_duplicates` | Safety |

Each claim is labelled with the kind of property it states about production's behaviour. Every
Lean theorem says that the claim function returns `true`, so the claim function itself terminates;
the label ignores that. A *safety* claim says that something bad never happens: an honest shard
rejected, a wrong or disagreeing decode, a noncanonical commitment decoding, a repeated index
counted. A *liveness* claim promises that something good does happen. C2 and C3' are both: they
promise that decoding an eligible set returns `Ok` with the data (C3': every eligible set, so no
set may fail where another succeeds). C6 and C9 name the error a rejection returns; that constrains
which outcome is returned, not whether decoding eventually answers, so they stay safety.

[`lean/CommonwareCoding.lean`](lean/CommonwareCoding.lean) runs `#check_claims`, the generic command of
[`verification/lean`](../lean), which fails unless every extracted function of `formal::claims` has a
theorem stating exactly that it returns `true`, using only `propext`, `Classical.choice` and
`Quot.sound`. The rest of the Lean is checked proof: `Layout` (prefix, padding and canonical width:
`extract_data` inverts `prepare_data`), `ModelSpec` (the model and the harness), `Collect` and `Steps`
(every loop of decode), `Decode`, `DecodeMain` and `Complete` (what a successful decode establishes,
and when decode succeeds), `Encode`, and one file per group of claims.

## Production's glue

The extraction covers `rules.rs`, not `reed_solomon.rs`: the striped, parallel codec, `H::hash_many`
and `hash_across`, the BMT and the conversion of errors. The tests in
[`formal/tests.rs`](../../coding/src/reed_solomon/formal/tests.rs) run every claim with SHA-256, the
production BMT and tables of production Reed-Solomon codewords (`mds` holds on them), check that the
model commits exactly like production's `encode` (same root and chunks), and run production's
`decode` beside the model's on honest and tampered codewords for every set of shards, requiring the
same result; a minifuzz test runs the claims on random data, configurations and tampering. These are
tests, not proofs.

## What is not proved

| Gap | Why |
| --- | --- |
| That production's codec is the MDS code the table models. | The algebraic assumption above; proved separately for `cryptography::reed_solomon`, and tested here. |
| Collision resistance of `H`, and completeness and binding of the BMT. | Not assumed: the claims name the collisions instead. A BMT target could discharge `root_collision` and `binding_broken` as collisions of `H`. |
| `reed_solomon.rs`: striping, tiling, thread-local coders, `check_many`, the codec of `Chunk`. | Outside `rules.rs`; tested. `check_many` calls the same `check_metadata` and `check_digest`. |
| Encoding succeeds for every payload within the limits. | The claims say what happens when it does; liveness of `encode` is not claimed. |

## Running it

`bash verification/coding/check.sh` runs the Rust tests of the module, extracts the crate again with
the pinned Charon and Aeneas (`verification/extract.sh coding`), fails if the committed extraction in
`lean/CommonwareCoding/Gen` differs, and builds the Lean. `FAST=1` skips the Rust; arguments name
Lean targets to build.
