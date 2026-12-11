//! The claims about the Reed-Solomon scheme. Every function here returns `true` on every input,
//! for every implementation of its traits whose functions return; Lean proves it for each
//! function of this module, and fails if one is missing.
//!
//! The code is production's own: `encode`, `check` and `decode` in
//! [`rules`](super::super::rules), run on the [`Model`] of [`super::environment::model`]. Each
//! claim takes the model and one struct of [`inputs`]; the claims that hold for every
//! implementation of production's [`Backend`] take any backend instead. The hash and the commitment are arbitrary,
//! so the claims that need them to bind name what would break it, in [`terms`]. The claims that need the erasure code assume its table is maximum distance
//! separable ([`mds`]).

use super::{
    super::rules::{Backend, Chunk, Error, check, decode, encode},
    environment::{
        harness::{
            CheckedShard, check_all, check_at, count_index, distinct, indices_of, open_at, swapped,
        },
        model::{Commitment, Digest, Model, code::mds},
    },
};
use crate::formal_hash::Hash;
use terms::{
    binding_broken, collide, each_checks, foreign, hash_collision, rejects_before_slots, valid,
};

/// **Every shard an encoding returns passes `check`.** (Safety.) Every shard that encoding returns
/// is at its own index and passes `check` there, with its own bytes and digest, unless the
/// commitment rejects the opening it made itself. It rules out an honest participant's shard being
/// rejected, which would stall decoding for a correct encoder. It holds for every encoding that
/// succeeds and pins every field of the checked shard, which decode later compares, so a `check`
/// that hashed other bytes, verified another position or recorded another commitment would break
/// it.
/// Depends 55% on trusted code (statement 21%, assumptions 32%, plumbing 2%) of 375 lines.
pub(crate) fn encoded_shards_check<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::EncodedShardsCheck,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let data: &[u8] = &input.data;
    if !valid(total, min) {
        return true;
    }
    match encode(model, total, min, data) {
        Ok((root, chunks)) => {
            chunks.len() == total as usize && each_checks(model, total, &root, &chunks)
        }
        Err(_) => true,
    }
}

/// **Any `min` checked shards decode to the encoded data.** (Safety and liveness.) Any `min` or
/// more distinct shards of an encoding, checked against its commitment and given in any order,
/// decode to the encoded data. This is the promise of `Scheme::decode` that `min` shards suffice,
/// without which erasure coding buys no availability. Every honest encoding meets its hypothesis,
/// and it requires `Ok` with the exact bytes, so a decode that always fails, which satisfies every
/// safety claim here, violates it.
/// Depends 33% on trusted code (statement 4%, assumptions 21%, plumbing 8%) of 715 lines.
pub(crate) fn encoded_shards_decode<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::EncodedShardsDecode,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let data: &[u8] = &input.data;
    let indices: &[u16] = &input.indices;
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    if indices.len() < min as usize || !distinct(indices) {
        return true;
    }
    match encode(model, total, min, data) {
        Ok((root, chunks)) => match check_at(model, total, &root, &chunks, indices) {
            Some(checked) => match decode(model, total, min, &root, &checked) {
                Ok(decoded) => decoded[..] == data[..],
                Err(_) => false,
            },
            None => true,
        },
        Err(_) => true,
    }
}

/// **Two sets of shards checked against one commitment decode to the same data.** (Safety.) Two
/// sets of shards checked against one commitment do not decode to different data, unless the
/// encodings of the two decode to commitments that collide ([`collide`]). It is the guarantee of
/// `Scheme::decode` that every participant decoding one commitment sees the same data, even from
/// different shards sent by a malicious encoder. The shard sets are arbitrary, so a decode that
/// reconstructed from `min` shards without checking the rest of the codeword against the commitment
/// would break it without any collision.
/// Depends 39% on trusted code (statement 13%, assumptions 20%, plumbing 6%) of 785 lines.
pub(crate) fn decodes_agree<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::TwoDecodes<C::Proof>,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let a: &[Chunk<Vec<u8>, C::Proof>] = &input.a;
    let b: &[Chunk<Vec<u8>, C::Proof>] = &input.b;
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    let (a, b) = match (
        check_all(model, total, root, a),
        check_all(model, total, root, b),
    ) {
        (Some(a), Some(b)) => (a, b),
        _ => return true,
    };
    match (
        decode(model, total, min, root, &a),
        decode(model, total, min, root, &b),
    ) {
        (Ok(x), Ok(y)) => x == y || collide(model, total, min, &x, &y),
        _ => true,
    }
}

/// **A commitment that decodes from one set of shards decodes from every set.** (Safety and
/// liveness.) If one set of shards checked against a commitment decodes to some data, every set of
/// `min` or more shards with distinct indices checked against it decodes to the same data, unless
/// one of its shards opens the commitment to another digest than the encoding of that data has
/// there, or collides with that encoding's shard ([`binding_broken`]). It rules out a commitment
/// that some participants decode and others, holding `min` checked shards, cannot: once anyone
/// decodes, everyone can. It is stronger than [`decodes_agree`], which a decode that fails on some
/// valid sets of shards still satisfies.
/// Depends 39% on trusted code (statement 10%, assumptions 20%, plumbing 9%) of 779 lines.
pub(crate) fn decoding_is_all_or_nothing<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::TwoDecodes<C::Proof>,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let a: &[Chunk<Vec<u8>, C::Proof>] = &input.a;
    let b: &[Chunk<Vec<u8>, C::Proof>] = &input.b;
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    if b.len() < min as usize || !distinct(&indices_of(b)) {
        return true;
    }
    let (checked_a, checked_b) = match (
        check_all(model, total, root, a),
        check_all(model, total, root, b),
    ) {
        (Some(x), Some(y)) => (x, y),
        _ => return true,
    };
    match decode(model, total, min, root, &checked_a) {
        Ok(data) => match decode(model, total, min, root, &checked_b) {
            Ok(other) => other == data || binding_broken(model, total, min, root, &data, b),
            Err(_) => binding_broken(model, total, min, root, &data, b),
        },
        Err(_) => true,
    }
}

/// **A commitment that decodes is the one its data encodes to.** (Safety.) If shards checked
/// against a commitment decode to some data, the commitment is the one encoding that data returns,
/// unless the commitment has no opening for a position of that encoding
/// ([`unopened`](terms::unopened)). This is the Unique Commitments guarantee of `Scheme`: a
/// commitment identifies its data, so callers can use it as the data's name. A commitment to another layout of the same bytes (other padding, width or
/// positions) would decode under a decode that did not re-encode and rebuild the commitment.
/// Depends 31% on trusted code (statement 4%, assumptions 22%, plumbing 5%) of 689 lines.
pub(crate) fn decode_commits_canonically<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::DecodeCommitsCanonically<C::Proof>,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let chunks: &[Chunk<Vec<u8>, C::Proof>] = &input.chunks;
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    let checked = match check_all(model, total, root, chunks) {
        Some(checked) => checked,
        None => return true,
    };
    match decode(model, total, min, root, &checked) {
        Ok(data) => match encode(model, total, min, &data[..]) {
            Ok((commitment, _)) => commitment == *root,
            Err(Error::InvalidProof) => true,
            Err(_) => false,
        },
        Err(_) => true,
    }
}

/// **Only a canonical encoding decodes.** (Safety.) A dishonest encoder commits to `values`, any
/// `total` shards, and hands out their openings. If any of them decode, `values` is exactly the
/// encoding of the decoded data, unless the two collide ([`collide_with`](terms::collide_with)): a
/// commitment to anything but a canonical encoding fails to decode, whether every original is among
/// the shards or not. It rules out the attack of committing to values that are not a codeword, or
/// not the canonical one, so that different sets of shards reconstruct different data. Any party
/// can build such a commitment, and a decode that skipped the comparison of the re-encoded recovery
/// shards, or the rebuild of the commitment after reconstruction, would accept it.
/// Depends 38% on trusted code (statement 10%, assumptions 21%, plumbing 7%) of 764 lines.
pub(crate) fn forged_codeword_fails<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::ForgedCodewordFails,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let values: &[Vec<u8>] = &input.values;
    let indices: &[u16] = &input.indices;
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    if values.len() != total as usize {
        return true;
    }
    let digests = model.hash_many(values);
    let tree = model.commitment.build(&digests);
    let root = model.commitment.root(&tree);
    match open_at(model, total, &tree, &root, values, indices) {
        Some(checked) => match decode(model, total, min, &root, &checked) {
            Ok(data) => terms::collide_with(model, total, min, &data, values),
            Err(_) => true,
        },
        None => true,
    }
}

/// **Decode rejects a shard checked against another commitment.** (Safety.) Decoding under a
/// commitment rejects any set of checked shards holding one checked against another commitment, as
/// production's `same` compares them. If every shard was, it rejects them with
/// `CommitmentMismatch`, unless the first shard is wider than any encoding produces or the code
/// does not support the shard counts. This is the Commitment Binding guarantee of
/// `Scheme::decode`: shards of separate encodings are never mixed into data neither committed to.
/// It holds for every backend and for arbitrary checked shards, so a foreign shard may carry the
/// same bytes as an honest one; decode must reject it on the commitment it was checked against, not
/// on its bytes.
/// Depends 11% on trusted code (statement 11%, assumptions 0%, plumbing 0%) of 379 lines.
pub(crate) fn decode_rejects_other_commitments<B: Backend<Shard = Vec<u8>, Digest = Digest>>(
    env: &B,
    input: &inputs::DecodeRejectsOtherCommitments,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let chunks: &[CheckedShard] = &input.chunks;
    if !valid(total, min) {
        return true;
    }
    let foreign = foreign(env, root, chunks);
    if foreign == 0 {
        return true;
    }
    match decode(env, total, min, root, chunks) {
        Ok(_) => false,
        Err(Error::CommitmentMismatch) => true,
        Err(Error::InvalidShardSize(_)) => true,
        Err(Error::UnsupportedShardCount(..)) => true,
        Err(_) => foreign < chunks.len(),
    }
}

/// **A commitment accepts one shard per index.** (Safety.) Two shards that pass `check` at one
/// index against one commitment are equal, unless the commitment opens that index to two digests or
/// the shards collide. It rules out a malicious encoder handing two participants different bytes
/// for one position, both accepted, which decode relies on to treat a checked shard as the
/// committed one. It pins every field `check` returns, so a `check` that took the digest from the
/// opening rather than hashing the shard would break it.
/// Depends 74% on trusted code (statement 17%, assumptions 57%, plumbing 0%) of 221 lines.
pub(crate) fn check_binds<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::CheckBinds<C::Proof>,
) -> bool {
    let total = input.total;
    let root = &input.root;
    let index = input.index;
    let a = &input.a;
    let b = &input.b;
    let x = match check(model, total, root, index, &a.shard, a.index, &a.proof) {
        Ok(x) => x,
        Err(_) => return true,
    };
    let y = match check(model, total, root, index, &b.shard, b.index, &b.proof) {
        Ok(y) => y,
        Err(_) => return true,
    };
    if x.shard == y.shard && x.digest == y.digest && x.root == y.root && x.index == y.index {
        return true;
    }
    if x.digest != y.digest {
        return model
            .commitment
            .verify(&a.proof, index as u32, &x.digest, root)
            && model
                .commitment
                .verify(&b.proof, index as u32, &y.digest, root);
    }
    hash_collision(model, &a.shard, &b.shard)
}

/// **Decode ignores the order of its shards.** (Safety.) Decoding a list of checked shards and the
/// list with any two of its shards exchanged both succeed with the same data or both fail. Every
/// reordering is a sequence of such exchanges, and the claim holds for every list, so decoding a
/// list and any reordering of it agree too. Shards arrive in any order, so without it two
/// participants holding the same shards could disagree. It holds for arbitrary checked shards
/// although decode takes its width from the first shard it is given, and a decode that took the
/// first `min` shards given rather than the shards at the first positions would break it.
/// Depends 30% on trusted code (statement 5%, assumptions 24%, plumbing 1%) of 488 lines.
pub(crate) fn decode_ignores_order<H: Hash<Vec<u8>, Digest = Digest>, C: Commitment>(
    model: &Model<H, C>,
    input: &inputs::DecodeIgnoresOrder,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let chunks: &[CheckedShard] = &input.chunks;
    let i = input.i;
    let j = input.j;
    if !valid(total, min) || i >= chunks.len() || j >= chunks.len() {
        return true;
    }
    let swapped = swapped(chunks, i, j);
    match (
        decode(model, total, min, root, chunks),
        decode(model, total, min, root, &swapped),
    ) {
        (Ok(x), Ok(y)) => x == y,
        (Err(_), Err(_)) => true,
        _ => false,
    }
}

/// **Decode rejects a repeated index.** (Safety.) Decoding fails when two shards share an index, so
/// no shard counts twice. When the code supports the shard counts and every shard passes the
/// per-shard checks that come first, it fails with `DuplicateIndex` of a repeated index. It holds
/// for every backend. It rules out reaching the `min` threshold by repeating one shard. A list of
/// honest shards with one repeated meets the hypothesis, and a decode that overwrote the earlier
/// shard at that position would count past `min` with fewer positions.
/// Depends 17% on trusted code (statement 14%, assumptions 0%, plumbing 3%) of 406 lines.
pub(crate) fn decode_rejects_duplicates<B: Backend<Shard = Vec<u8>, Digest = Digest>>(
    env: &B,
    input: &inputs::DecodeRejectsDuplicates,
) -> bool {
    let total = input.params.total;
    let min = input.params.min;
    let root = &input.root;
    let chunks: &[CheckedShard] = &input.chunks;
    let i = input.i;
    let j = input.j;
    if !valid(total, min) {
        return true;
    }
    if i >= chunks.len() || j >= chunks.len() || i == j || chunks[i].index != chunks[j].index {
        return true;
    }
    match decode(env, total, min, root, chunks) {
        Ok(_) => false,
        Err(Error::DuplicateIndex(index)) => count_index(chunks, index) >= 2,
        Err(Error::UnsupportedShardCount(..)) => true,
        Err(_) => rejects_before_slots(env, total, root, chunks),
    }
}

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;
