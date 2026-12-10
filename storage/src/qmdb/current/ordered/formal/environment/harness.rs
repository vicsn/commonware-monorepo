//! Production's `excludes` run on a database's active updates, for the claims in
//! [`super::super::claims`].

use super::super::super::exclusion::excludes;

/// How many of the active updates (`keys[i]` with next key `nexts[i]`) exclude `query` by
/// production's [`excludes`].
pub(crate) fn excluding(keys: &[u64], nexts: &[u64], query: u64) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < keys.len() {
        if excludes(&keys[i], &nexts[i], &query) {
            count += 1;
        }
        i += 1;
    }
    count
}
