//! The claims about the Reed-Solomon scheme. Every function here returns `true` on every input,
//! for every implementation of its traits whose functions return; Lean proves it for each
//! function of this module, and fails if one is missing.
//!
//! The code is production's own: `encode`, `check` and `decode` in
//! [`rules`](super::super::rules), run on the [`Model`] of [`super::model`]. The hash and the
//! commitment are arbitrary, so the claims that need them to bind name what would break it, in
//! [`terms`]. The claims that need the erasure code assume its table is maximum distance
//! separable ([`mds`]).

use super::{
    super::rules::{Chunk, Error, check, decode, encode},
    harness::{
        CheckedShard, check_against, check_all, check_at, count_index, digests_of, distinct,
        indices_of, open_at, permutation, reorder,
    },
    model::{Commitment, Digest, Hash, Model, mds},
};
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
pub(crate) fn encoded_shards_check<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    data: &[u8],
) -> bool {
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
pub(crate) fn encoded_shards_decode<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    data: &[u8],
    indices: &[u16],
) -> bool {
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
pub(crate) fn decodes_agree<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    a: &[Chunk<Vec<u8>, C::Proof>],
    b: &[Chunk<Vec<u8>, C::Proof>],
) -> bool {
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
pub(crate) fn decoding_is_all_or_nothing<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    a: &[Chunk<Vec<u8>, C::Proof>],
    b: &[Chunk<Vec<u8>, C::Proof>],
) -> bool {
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
/// unless the commitment has no opening for a position of that encoding ([`unopened`]). This is the
/// Unique Commitments guarantee of `Scheme`: a commitment identifies its data, so callers can use
/// it as the data's name. A commitment to another layout of the same bytes (other padding, width or
/// positions) would decode under a decode that did not re-encode and rebuild the commitment.
pub(crate) fn decode_commits_canonically<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    chunks: &[Chunk<Vec<u8>, C::Proof>],
) -> bool {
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
pub(crate) fn forged_codeword_fails<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    values: &[Vec<u8>],
    indices: &[u16],
) -> bool {
    if !valid(total, min) || !mds(&model.words, total as usize, min as usize) {
        return true;
    }
    if values.len() != total as usize {
        return true;
    }
    let digests = digests_of(model, values);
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
/// commitment rejects any set holding a shard checked against another commitment, each of `chunks`
/// checked against the commitment at its position in `commitments`. If every shard was, it rejects
/// them with `CommitmentMismatch`, unless the first shard is wider than any encoding produces. This
/// is the Commitment Binding guarantee of `Scheme::decode`: shards of separate encodings are never
/// mixed into data neither committed to. The shards are arbitrary, so a foreign shard may carry the
/// same bytes as an honest one; decode must reject it on the commitment it was checked against, not
/// on its bytes.
pub(crate) fn decode_rejects_other_commitments<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    commitments: &[Digest],
    chunks: &[Chunk<Vec<u8>, C::Proof>],
) -> bool {
    if !valid(total, min) || commitments.len() != chunks.len() {
        return true;
    }
    let checked = match check_against(model, total, commitments, chunks) {
        Some(checked) => checked,
        None => return true,
    };
    let foreign = foreign(root, commitments);
    if foreign == 0 {
        return true;
    }
    match decode(model, total, min, root, &checked) {
        Ok(_) => false,
        Err(Error::CommitmentMismatch) => true,
        Err(Error::InvalidShardSize(_)) => true,
        Err(_) => foreign < checked.len(),
    }
}

/// **A commitment accepts one shard per index.** (Safety.) Two shards that pass `check` at one
/// index against one commitment are equal, unless the commitment opens that index to two digests or
/// the shards collide. It rules out a malicious encoder handing two participants different bytes
/// for one position, both accepted, which decode relies on to treat a checked shard as the
/// committed one. It pins every field `check` returns, so a `check` that took the digest from the
/// opening rather than hashing the shard would break it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_binds<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    root: &Digest,
    index: u16,
    a: &Chunk<Vec<u8>, C::Proof>,
    b: &Chunk<Vec<u8>, C::Proof>,
) -> bool {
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

/// **Decode ignores the order of its shards.** (Safety.) Decoding a list of checked shards and any
/// reordering of it both succeed with the same data or both fail. Shards arrive in any order, so
/// without it two participants holding the same shards could disagree. It holds for arbitrary
/// checked shards although decode takes its width from the first shard it is given, and a decode
/// that took the first `min` shards given rather than the shards at the first positions would break
/// it.
pub(crate) fn decode_ignores_order<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    chunks: &[CheckedShard],
    order: &[usize],
) -> bool {
    if !valid(total, min) || !permutation(order, chunks.len()) {
        return true;
    }
    let reordered = reorder(chunks, order);
    match (
        decode(model, total, min, root, chunks),
        decode(model, total, min, root, &reordered),
    ) {
        (Ok(x), Ok(y)) => x == y,
        (Err(_), Err(_)) => true,
        _ => false,
    }
}

/// **Decode rejects a repeated index.** (Safety.) Decoding fails when two shards share an index, so
/// no shard counts twice. When every shard passes the per-shard checks that come first, it fails
/// with `DuplicateIndex` of a repeated index. It rules out reaching the `min` threshold by
/// repeating one shard. A list of honest shards with one repeated meets the hypothesis, and a
/// decode that overwrote the earlier shard at that position would count past `min` with fewer
/// positions.
pub(crate) fn decode_rejects_duplicates<H: Hash, C: Commitment>(
    model: &Model<H, C>,
    total: u16,
    min: u16,
    root: &Digest,
    chunks: &[CheckedShard],
    i: usize,
    j: usize,
) -> bool {
    if !valid(total, min) {
        return true;
    }
    if i >= chunks.len() || j >= chunks.len() || i == j || chunks[i].index != chunks[j].index {
        return true;
    }
    match decode(model, total, min, root, chunks) {
        Ok(_) => false,
        Err(Error::DuplicateIndex(index)) => count_index(chunks, index) >= 2,
        Err(_) => rejects_before_slots(total, root, chunks),
    }
}

/// What the claims are stated in.
pub(crate) mod terms {
    use super::super::{
        super::rules::{Chunk, Error, MAX_DATA, check, codeword_fits, encode},
        harness::{CheckedShard, digests_of, shards_of},
        model::{Commitment, Digest, Hash, Model},
    };

    /// Whether `0 < min < total`, which every configuration satisfies.
    pub(crate) fn valid(total: u16, min: u16) -> bool {
        min > 0 && total > min
    }

    /// Two different shards with one digest.
    pub(crate) fn hash_collision<H: Hash, C>(model: &Model<H, C>, a: &[u8], b: &[u8]) -> bool {
        a != b && model.hasher.hash(a) == model.hasher.hash(b)
    }

    /// Whether `chunk`'s opening claims `total` positions and opens its index of `root` to the
    /// digest of its shard.
    pub(crate) fn opens<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        root: &Digest,
        chunk: &Chunk<Vec<u8>, C::Proof>,
    ) -> bool {
        model.commitment.leaves(&chunk.proof) == total as u32
            && model.commitment.verify(
                &chunk.proof,
                chunk.index as u32,
                &model.hasher.hash(&chunk.shard),
                root,
            )
    }

    /// Whether each of `chunks` is at its own index and, if the commitment accepts the opening it
    /// carries ([`opens`]), passes `check` there with its own bytes, digest, commitment and index.
    pub(crate) fn each_checks<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        root: &Digest,
        chunks: &[Chunk<Vec<u8>, C::Proof>],
    ) -> bool {
        let mut i = 0;
        while i < chunks.len() {
            if !checks_at(model, total, root, i, &chunks[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether `chunk` is at index `i` and, if the commitment accepts its opening, passes
    /// `check` there with its own bytes, digest, commitment and index.
    fn checks_at<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        root: &Digest,
        i: usize,
        chunk: &Chunk<Vec<u8>, C::Proof>,
    ) -> bool {
        if chunk.index as usize != i {
            return false;
        }
        if !opens(model, total, root, chunk) {
            return true;
        }
        match check(
            model,
            total,
            root,
            i as u16,
            &chunk.shard,
            chunk.index,
            &chunk.proof,
        ) {
            Ok(checked) => {
                checked.shard == chunk.shard
                    && checked.digest == model.hasher.hash(&chunk.shard)
                    && checked.root == *root
                    && checked.index == chunk.index
            }
            Err(_) => false,
        }
    }

    /// Whether encoding `data` fails because the commitment has no opening for one of its
    /// positions.
    pub(crate) fn unopened<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        min: u16,
        data: &[u8],
    ) -> bool {
        match encode(model, total, min, data) {
            Err(Error::InvalidProof) => true,
            _ => false,
        }
    }

    /// Two different digest vectors with one commitment.
    pub(crate) fn root_collision<H, C: Commitment>(
        model: &Model<H, C>,
        a: &[Digest],
        b: &[Digest],
    ) -> bool {
        a != b
            && model.commitment.root(&model.commitment.build(a))
                == model.commitment.root(&model.commitment.build(b))
    }

    /// A position at which `a` and `b` hold two different shards with one digest.
    pub(crate) fn shards_collide<H: Hash, C>(
        model: &Model<H, C>,
        a: &[Vec<u8>],
        b: &[Vec<u8>],
    ) -> bool {
        let mut i = 0;
        while i < a.len() && i < b.len() {
            if hash_collision(model, &a[i], &b[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether the shards of the encoding of `data` are `values`, or collide with them: the
    /// digest vectors differ but have one commitment, or a position holds two different shards
    /// with one digest. Also holds when the encoding is [`unopened`].
    pub(crate) fn collide_with<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        min: u16,
        data: &[u8],
        values: &[Vec<u8>],
    ) -> bool {
        match encode(model, total, min, data) {
            Ok((_, chunks)) => {
                let shards = shards_of(&chunks);
                shards[..] == values[..]
                    || root_collision(
                        model,
                        &digests_of(model, &shards),
                        &digests_of(model, values),
                    )
                    || shards_collide(model, &shards, values)
            }
            Err(Error::InvalidProof) => true,
            Err(_) => false,
        }
    }

    /// Whether the encodings of `x` and `y` are equal or collide: their digest vectors differ but
    /// have one commitment, or a position holds two different shards with one digest. Also holds
    /// when either encoding is [`unopened`].
    pub(crate) fn collide<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        min: u16,
        x: &[u8],
        y: &[u8],
    ) -> bool {
        if unopened(model, total, min, x) {
            return true;
        }
        match encode(model, total, min, y) {
            Ok((_, chunks)) => collide_with(model, total, min, x, &shards_of(&chunks)),
            Err(Error::InvalidProof) => true,
            Err(_) => false,
        }
    }

    /// Whether one of `chunks` breaks the binding of `root` to the encoding of `data`: `root` is
    /// the commitment to that encoding's digests and the chunk's opening verifies for another
    /// digest at its index, or the chunk's shard differs from that encoding's but has its
    /// digest. Also holds when the encoding is [`unopened`].
    pub(crate) fn binding_broken<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        total: u16,
        min: u16,
        root: &Digest,
        data: &[u8],
        chunks: &[Chunk<Vec<u8>, C::Proof>],
    ) -> bool {
        let shards = match encode(model, total, min, data) {
            Ok((_, encoded)) => shards_of(&encoded),
            Err(Error::InvalidProof) => return true,
            Err(_) => return false,
        };
        let digests = digests_of(model, &shards);
        let committed = model.commitment.root(&model.commitment.build(&digests)) == *root;
        let mut i = 0;
        while i < chunks.len() {
            if breaks(model, root, committed, &shards, &digests, &chunks[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether `chunk` opens `root`, the commitment to `digests` if `committed`, to another
    /// digest than `digests` has at its index, or its shard differs from `shards`' there but
    /// has its digest.
    fn breaks<H: Hash, C: Commitment>(
        model: &Model<H, C>,
        root: &Digest,
        committed: bool,
        shards: &[Vec<u8>],
        digests: &[Digest],
        chunk: &Chunk<Vec<u8>, C::Proof>,
    ) -> bool {
        let index = chunk.index as usize;
        if index >= shards.len() || index >= digests.len() {
            return false;
        }
        let digest = model.hasher.hash(&chunk.shard);
        if digest != digests[index] {
            committed
                && model
                    .commitment
                    .verify(&chunk.proof, index as u32, &digest, root)
        } else {
            chunk.shard != shards[index]
        }
    }

    /// The number of `commitments` that are not `root`.
    pub(crate) fn foreign(root: &Digest, commitments: &[Digest]) -> usize {
        let mut count = 0;
        let mut i = 0;
        while i < commitments.len() {
            if commitments[i] != *root {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// Whether decode rejects `chunks` before it indexes them by position: the first is wider
    /// than any encoding produces, or one was checked against another commitment, has another
    /// width than the first, or has an index out of range.
    pub(crate) fn rejects_before_slots(total: u16, root: &Digest, chunks: &[CheckedShard]) -> bool {
        if chunks.is_empty() {
            return true;
        }
        let width = chunks[0].shard.len();
        if width > MAX_DATA || !codeword_fits(total as usize, width) {
            return true;
        }
        let mut i = 0;
        while i < chunks.len() {
            if rejected(total, root, width, &chunks[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether `chunk` was checked against another commitment than `root`, is not `width` bytes
    /// wide, or has an index out of range.
    fn rejected(total: u16, root: &Digest, width: usize, chunk: &CheckedShard) -> bool {
        chunk.root != *root || chunk.shard.len() != width || chunk.index >= total
    }
}
