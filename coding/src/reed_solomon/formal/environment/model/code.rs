//! The erasure code as a table of codewords: when a codeword is well formed, and the maximum
//! distance separable assumption the claims about decoding rest on ([`mds`]).

/// Whether `word` has `n` shards, all of one width.
pub(crate) const fn well_formed(word: &[Vec<u8>], n: usize) -> bool {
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
pub(crate) fn starts_with(word: &[Vec<u8>], originals: &[Vec<u8>]) -> bool {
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
pub(crate) fn passes_through(word: &[Vec<u8>], offset: usize, shards: &[(usize, Vec<u8>)]) -> bool {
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
pub(crate) fn shards_from(word: &[Vec<u8>], from: usize) -> Vec<Vec<u8>> {
    let mut shards = Vec::new();
    let mut i = from;
    while i < word.len() {
        shards.push(word[i].clone());
        i += 1;
    }
    shards
}
