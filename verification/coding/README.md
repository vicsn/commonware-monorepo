# Reed-Solomon coding scheme, proved in Lean

Production encodes, checks and decodes every `ReedSolomon<H>` shard through
[`coding/src/reed_solomon/rules.rs`](../../coding/src/reed_solomon/rules.rs): `encode`, `check` and
`decode` fix the payload layout, which shards a decode trusts, recomputes or compares, and what it
checks against the commitment, over the trait `Backend` (an erasure code, a shard hash and a vector
commitment). [`reed_solomon.rs`](../../coding/src/reed_solomon.rs) instantiates it with
`commonware_cryptography::reed_solomon` striped across the caller's `Strategy`, the scheme's hasher
`H` and `commonware_storage::bmt`, and keeps every public type and signature. The claims run
`rules.rs`, which this crate compiles unchanged and which has no imports. The method is that of
[`verification`](../README.md).

## What an auditor reads

Only Rust. Everything added to verify the scheme lives in one module beside the rules,
[`reed_solomon/formal.rs`](../../coding/src/reed_solomon/formal.rs), compiled only for tests and
the `fuzzing` feature. Its files follow the [layout](../README.md#layout-of-a-formal-module):

- [`formal/claims.rs`](../../coding/src/reed_solomon/formal/claims.rs): read all of it. Each claim takes the model, or
  any `Backend` when it holds for every one (`decode_rejects_other_commitments`,
  `decode_rejects_duplicates`), and one struct of [`claims/inputs.rs`](../../coding/src/reed_solomon/formal/claims/inputs.rs), also read in full;
  [`claims/terms.rs`](../../coding/src/reed_solomon/formal/claims/terms.rs) says what a hash or commitment collision is and what
  breaking the binding of a commitment is.
- [`formal/attacker.rs`](../../coding/src/reed_solomon/formal/attacker.rs): read all of it. The shards an adversary hands out
  (`Shards`: any bytes, index and opening) and the values a dishonest encoder commits to
  (`Codeword`).
- [`formal/environment/model.rs`](../../coding/src/reed_solomon/formal/environment/model.rs): read all of it. It is the instance
  of `Backend` the claims run on:
  - the hash: any `Hash` of the shared hash model
    ([`cryptography/src/formal/environment.rs`](../../cryptography/src/formal/environment.rs))
    from shards to a 32-byte digest. It is not assumed collision resistant.
  - `Commitment`: any vector commitment over digests (production's BMT is one). Nothing is assumed:
    not that an honest opening verifies, not that a root binds its digests.
  - `Model::words`: the erasure code as a table of codewords of `n` shards. Encoding originals
    returns the recovery shards of the first codeword that starts with them; recovering from `k`
    shards returns the first codeword through them; both fail without one. Production checks that
    every shard of a codeword it encodes or decodes has one width, so the table need not.
  - `mds`, in [`environment/model/code.rs`](../../coding/src/reed_solomon/formal/environment/model/code.rs) with the other
    functions on codewords: a decidable check that the table is maximum distance separable (two
    codewords that agree on `k` positions are equal). Every claim about the code takes it as a
    premise.
- [`formal/environment/harness.rs`](../../coding/src/reed_solomon/formal/environment/harness.rs): little review. It checks lists
  of shards for the claims and feeds a byte slice to `encode`.
- [`formal/fuzz.rs`](../../coding/src/reed_solomon/formal/fuzz.rs) and [`formal/tests.rs`](../../coding/src/reed_solomon/formal/tests.rs): read as tests; see
  [Tests against production](#tests-against-production).

## What is proved

Every claim takes a valid configuration (`0 < min < total`). "Collision" means one the claim names
and checks itself: two different shards with one digest (`hash_collision`), two different digest
vectors with one commitment (`root_collision`), or an opening that verifies a digest other than the
committed one at a position (`binding_broken`, `check_binds`). The commitment's own completeness is
named the same way (`opens`, `unopened`).

| Property | Claims | Kind |
| --- | --- | --- |
| Completeness: every shard `encode` returns is at its own index and passes `check` there with its own bytes, digest, commitment and index, unless the commitment rejects the opening it made | `encoded_shards_check` | Safety |
| Correctness: any `min` or more distinct shards of an encoding, checked against its commitment, in any order, decode to the data | `encoded_shards_decode` | Safety and liveness |
| Agreement: two sets of shards checked against one commitment never decode to different data, unless the encodings of the two results collide | `decodes_agree` | Safety |
| All or nothing: if one set checked against a commitment decodes to some data, every set of `min` or more distinct shards checked against it decodes to that data, unless one of its shards breaks the binding to that data's encoding | `decoding_is_all_or_nothing` | Safety and liveness |
| Unique commitments: if shards checked against a commitment decode to some data, the commitment is the one `encode` returns for that data, unless the commitment has no opening for a position of that encoding | `decode_commits_canonically` | Safety |
| Malicious encoder: if an encoder commits to any `total` values and hands out their openings, a successful decode of any of them returns data whose encoding is exactly those values, unless they collide; so a commitment to anything else fails, with every original present (re-encode and compare) or not (reconstruct and rebuild the root) | `forged_codeword_fails` | Safety |
| Commitment binding: on every backend, decode under a commitment rejects every set of checked shards holding one checked against another commitment, as the backend's `same` compares them; if all were, the error is `CommitmentMismatch` unless the first shard is wider than any encoding or the code does not support the shard counts | `decode_rejects_other_commitments` | Safety |
| Check binding: two shards that pass `check` at one index against one commitment are equal, unless the commitment opens that index to two digests or the shards collide | `check_binds` | Safety |
| Order independence: decoding a list of checked shards and the list with any two shards exchanged both return the same data or both fail (no premise beyond the configuration); as every reordering is a sequence of exchanges, so do a list and any reordering of it | `decode_ignores_order` | Safety |
| Duplicate rejection: on every backend, a repeated index makes decode fail, so no shard counts twice; when the code supports the shard counts and every shard passes the per-shard checks that come first, the error is `DuplicateIndex` of a repeated index | `decode_rejects_duplicates` | Safety |

`decoding_is_all_or_nothing` is liveness although its premise is a successful decode: from that
decode it promises `Ok` with the data for every other eligible set, so no set may fail where another
succeeds.

[`lean/CommonwareCoding.lean`](lean/CommonwareCoding.lean) runs `#check_claims`. Besides one proof
file per group of claims, the Lean holds `Layout` (prefix, padding and canonical width:
`extract_data` inverts `prepare_data`), `ModelSpec` (the model and the harness), `Collect` and
`Steps` (every loop of decode), `Decode`, `DecodeMain` and `Complete` (what a successful decode
establishes, and when decode succeeds) and `Encode`.

## The algebraic assumption

The proofs do not depend on the Reed-Solomon algebra (that `commonware_cryptography::reed_solomon`
is a correct MDS code is proved separately). They hold for every table of codewords that passes `mds`. The assumption that connects them to
production is: **production's codec behaves as a lookup in such a table**, namely for each shard
width it is a systematic code over `GF(2^16)^(w/2)` in which `k` positions determine a codeword and
every `k` values lie on one, its `encode` returns the recovery shards of the codeword with the given
originals, and its `recover` returns the codeword through the given `k` shards. Reed-Solomon has
these properties; every run of production's codec is then a run on the table of the codewords it
touches. The tests check it on production's codec (below).

A symbolic instance (free terms) cannot model this: a code whose `k` positions determine `n` shards
needs an equational theory, and a malicious encoder commits to `n` values on no codeword. The table
keeps the trusted statement to one decidable predicate on concrete data.

## Tests against production

The extraction covers `rules.rs`, not `reed_solomon.rs`: the striped, parallel codec, `H::hash_many`
and `hash_across`, the BMT and the conversion of errors. [`formal/fuzz.rs`](../../coding/src/reed_solomon/formal/fuzz.rs) holds
the production environment (SHA-256, the production BMT and tables of production Reed-Solomon
codewords, on which `mds` holds), a `Claim` enum with one variant per input, `check`, which runs
the claims of a `Claim`, and builders of honest inputs. Its `fuzz` runs every claim on an honest
encoding and a tampered one drawn from the fuzzer's bytes, compares the model's decode with
production's, and, with the `arbitrary` feature, runs `check` on an arbitrary `Claim`. The tests in
[`formal/tests.rs`](../../coding/src/reed_solomon/formal/tests.rs) run every claim through `check` on every set of shards, check
that the model commits exactly like production's `encode` (same root and chunks), and run
production's `decode` beside the model's on honest and tampered codewords for every set of shards,
requiring the same result. `minifuzz_claims` runs `fuzz`.

## What is not proved

| Gap | Why |
| --- | --- |
| That production's codec is the MDS code the table models. | The algebraic assumption above; proved separately for `cryptography::reed_solomon`, and tested here. |
| Collision resistance of `H`, and completeness and binding of the BMT. | Not assumed: the claims name the collisions instead. A BMT target could discharge `root_collision` and `binding_broken` as collisions of `H`. |
| `reed_solomon.rs`: striping, tiling, thread-local coders, `check_many`, the codec of `Chunk`. | Outside `rules.rs`; tested. `check_many` calls the same `check_metadata` and `check_digest`. |
| That production's `Backend::same` is digest equality. | `decode_rejects_other_commitments` and `decode_rejects_duplicates` hold for every backend, so they call a shard foreign when `same` says so; production's `same` is `a == b`. |
| Encoding succeeds for every payload within the limits. | The claims say what happens when it does; liveness of `encode` is not claimed. |

## Running it

`bash verification/coding/check.sh` runs the Rust tests of the module, including `minifuzz_claims`,
then `verification/prove.sh coding`. `FAST=1` skips the Rust; arguments name Lean targets to build.
The fuzz target `reed_solomon_formal` of [`coding/fuzz`](../../coding/fuzz) runs `fuzz` under
libFuzzer (`cargo fuzz run reed_solomon_formal` in `coding/fuzz`).
`verification/coverage/run.sh coding/` reports which public entrypoints of `commonware-coding`
reach the production functions the claims cover.
