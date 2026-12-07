//! The instance of production's [`Backend`] that the claims run on.
//!
//! These are the assumptions the claims rest on, so an auditor reads all of this file.
//!
//! - Hashing is any function `Hash::hash` from bytes to a 32-byte [`Digest`]. It is not assumed
//!   collision resistant: a claim that needs two shards with one digest to be equal says so, and
//!   holds whenever the two shards it names do not collide.
//! - The commitment is any vector commitment [`Commitment`] over digests (production's BMT is
//!   one). Nothing is assumed about it: a claim that needs an opening to verify, or a root to
//!   bind its digests, says so and names the opening or the two digest vectors that would break
//!   it.
//! - The erasure code is a table of codewords, [`Model::words`], read as the set of codewords of
//!   a code over `n` shards. A word counts only if it has `n` shards of one width
//!   ([`well_formed`]). Encoding the originals of a codeword returns its recovery shards, and
//!   recovering from `k` shards returns the first codeword through them; both fail when the
//!   table has no such codeword. The claims that need it assume the table is maximum distance
//!   separable ([`mds`]): two codewords that agree on `k` positions agree everywhere.
//!
//! Reed-Solomon over `GF(2^16)^(w/2)` is such a code for every shard width `w`: `k` positions
//! determine a codeword, and every `k` values lie on one, so every run of production's codec is
//! a run on the table of the codewords it touches. That this holds for
//! `commonware_cryptography::reed_solomon` is the algebraic assumption of these claims; the tests
//! compare the table with production's codec, and the algebra is proved separately.

use super::super::rules::{Backend, Payload};

/// A digest.
pub(crate) type Digest = [u8; 32];

/// A hash function over shards. Nothing is assumed about it.
pub(crate) trait Hash {
    /// The digest of `bytes`.
    fn hash(&self, bytes: &[u8]) -> Digest;
}

/// A vector commitment over digests. Nothing is assumed about it.
pub(crate) trait Commitment {
    /// The structure built over a vector of digests.
    type Tree;
    /// An opening of one position.
    type Proof;

    /// The structure over `digests`.
    fn build(&self, digests: &[Digest]) -> Self::Tree;

    /// The commitment of `tree`.
    fn root(&self, tree: &Self::Tree) -> Digest;

    /// The opening of position `index` of `tree`, if any.
    fn prove(&self, tree: &Self::Tree, index: u32) -> Option<Self::Proof>;

    /// The number of positions `proof` claims.
    fn leaves(&self, proof: &Self::Proof) -> u32;

    /// Whether `proof` opens position `index` of `root` to `digest`.
    fn verify(&self, proof: &Self::Proof, index: u32, digest: &Digest, root: &Digest) -> bool;
}

/// The erasure code as a table of codewords, with a hash function and a vector commitment.
pub(crate) struct Model<H, C> {
    /// The codewords, each a vector of shards.
    pub(crate) words: Vec<Vec<Vec<u8>>>,
    pub(crate) hasher: H,
    pub(crate) commitment: C,
}

/// Whether `word` has `n` shards, all of one width.
pub(crate) fn well_formed(word: &[Vec<u8>], n: usize) -> bool {
    if word.len() != n {
        return false;
    }
    let mut i = 0;
    while i < n {
        if word[i].len() != word[0].len() {
            return false;
        }
        i += 1;
    }
    true
}

/// The number of the first `n` positions at which `a` and `b` hold the same shard.
pub(crate) fn agreements(a: &[Vec<u8>], b: &[Vec<u8>], n: usize) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < n {
        if a[i] == b[i] {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Whether every well-formed codeword of `words` that agrees with `word` on `k` of its `n`
/// positions agrees with it on all.
fn determined(words: &[Vec<Vec<u8>>], word: &[Vec<u8>], n: usize, k: usize) -> bool {
    let mut b = 0;
    while b < words.len() {
        if well_formed(&words[b], n) {
            let count = agreements(word, &words[b], n);
            if count >= k && count != n {
                return false;
            }
        }
        b += 1;
    }
    true
}

/// Whether any two well-formed codewords of `n` shards that agree on `k` positions agree on all.
pub(crate) fn mds(words: &[Vec<Vec<u8>>], n: usize, k: usize) -> bool {
    let mut a = 0;
    while a < words.len() {
        if well_formed(&words[a], n) && !determined(words, &words[a], n, k) {
            return false;
        }
        a += 1;
    }
    true
}

/// Whether `word` has `originals` as its first shards.
fn starts_with(word: &[Vec<u8>], originals: &[Vec<u8>]) -> bool {
    let mut i = 0;
    while i < originals.len() {
        if word[i] != originals[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `word` holds `shards` at the positions they name, offset by `offset`.
fn passes_through(word: &[Vec<u8>], offset: usize, shards: &[(usize, Vec<u8>)]) -> bool {
    let mut i = 0;
    while i < shards.len() {
        let position = offset + shards[i].0;
        if position >= word.len() || word[position] != shards[i].1 {
            return false;
        }
        i += 1;
    }
    true
}

/// Shards `from..word.len()` of `word`.
fn shards_from(word: &[Vec<u8>], from: usize) -> Vec<Vec<u8>> {
    let mut shards = Vec::new();
    let mut i = from;
    while i < word.len() {
        shards.push(word[i].clone());
        i += 1;
    }
    shards
}

impl Payload for &[u8] {
    fn remaining(&self) -> usize {
        self.len()
    }

    fn copy_into(self, dst: &mut [u8]) {
        dst.copy_from_slice(&self[..dst.len()]);
    }
}

impl<H: Hash, C: Commitment> Backend for Model<H, C> {
    type Shard = Vec<u8>;
    type Digest = Digest;
    type Tree = C::Tree;
    type Proof = C::Proof;
    type Error = ();

    fn bytes<'a>(&self, shard: &'a Vec<u8>) -> &'a [u8] {
        shard
    }

    fn supports(&self, _k: usize, _m: usize) -> bool {
        true
    }

    fn split(&self, padded: Vec<u8>, k: usize, shard_len: usize) -> Vec<Vec<u8>> {
        let mut shards = Vec::new();
        let mut i = 0;
        while i < k {
            shards.push(padded[i * shard_len..(i + 1) * shard_len].to_vec());
            i += 1;
        }
        shards
    }

    fn encode(&self, k: usize, m: usize, originals: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, ()> {
        if originals.len() != k {
            return Err(());
        }
        let mut w = 0;
        while w < self.words.len() {
            if well_formed(&self.words[w], k + m) && starts_with(&self.words[w], originals) {
                return Ok(shards_from(&self.words[w], k));
            }
            w += 1;
        }
        Err(())
    }

    fn recover(
        &self,
        k: usize,
        m: usize,
        originals: &[(usize, Vec<u8>)],
        recoveries: &[(usize, Vec<u8>)],
    ) -> Result<Vec<Vec<u8>>, ()> {
        let mut w = 0;
        while w < self.words.len() {
            if well_formed(&self.words[w], k + m)
                && passes_through(&self.words[w], 0, originals)
                && passes_through(&self.words[w], k, recoveries)
            {
                return Ok(self.words[w].clone());
            }
            w += 1;
        }
        Err(())
    }

    fn hash(&self, shard: &Vec<u8>) -> Digest {
        self.hasher.hash(shard)
    }

    fn hash_many(&self, shards: &[Vec<u8>]) -> Vec<Digest> {
        let mut digests = Vec::new();
        let mut i = 0;
        while i < shards.len() {
            digests.push(self.hasher.hash(&shards[i]));
            i += 1;
        }
        digests
    }

    fn same(&self, a: &Digest, b: &Digest) -> bool {
        a == b
    }

    fn build(&self, digests: &[Digest]) -> C::Tree {
        self.commitment.build(digests)
    }

    fn root(&self, tree: &C::Tree) -> Digest {
        self.commitment.root(tree)
    }

    fn prove(&self, tree: &C::Tree, index: u32) -> Option<C::Proof> {
        self.commitment.prove(tree, index)
    }

    fn leaves(&self, proof: &C::Proof) -> u32 {
        self.commitment.leaves(proof)
    }

    fn verify(&self, proof: &C::Proof, index: u32, digest: &Digest, root: &Digest) -> bool {
        self.commitment.verify(proof, index, digest, root)
    }
}
