//! Keys as byte strings, ordered as production orders keys, and production's `excludes` run on a
//! database's active updates, for the claims in [`super::super::claims`].

use super::super::super::exclusion::excludes;
use crate::formal_hash::bytes_eq;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// A key: its bytes, ordered byte-lexicographically.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[cfg_attr(any(test, feature = "fuzzing"), derive(Debug))]
pub struct Key(pub Vec<u8>);

/// Whether `a` sorts before `b` byte-lexicographically.
pub(crate) const fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        bytes_eq(&self.0, &other.0)
    }
}

impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if bytes_lt(&self.0, &other.0) {
            Some(Ordering::Less)
        } else if bytes_eq(&self.0, &other.0) {
            Some(Ordering::Equal)
        } else {
            Some(Ordering::Greater)
        }
    }

    fn lt(&self, other: &Self) -> bool {
        bytes_lt(&self.0, &other.0)
    }
}

/// How many of the active updates (`keys[i]` with next key `nexts[i]`) exclude `query` by
/// production's [`excludes`].
pub(crate) fn excluding(keys: &[Key], nexts: &[Key], query: &Key) -> usize {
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
pub(crate) fn excluded_by(keys: &[Key], nexts: &[Key], i: usize, query: &Key) -> bool {
    excludes(&keys[i], &nexts[i], query)
}
