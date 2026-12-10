//! Production's `excludes` run on a database's active updates, for the claims in
//! [`super::super::claims`].

use super::super::super::exclusion::excludes;

/// How many of the active updates (`keys[i]` with next key `nexts[i]`) exclude `query` by
/// production's [`excludes`].
pub(crate) fn excluding(keys: &[u64], nexts: &[u64], query: u64) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < keys.len() {
        if excluded_by(keys, nexts, i, query) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Whether the update at `i` excludes `query` by production's [`excludes`].
///
/// # Panics
///
/// Panics if `i` is out of bounds of `keys` or `nexts`.
pub(crate) fn excluded_by(keys: &[u64], nexts: &[u64], i: usize, query: u64) -> bool {
    excludes(&keys[i], &nexts[i], &query)
}
