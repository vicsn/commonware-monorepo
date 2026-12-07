//! Keys as byte strings, ordered as production orders keys, and production's `excludes` run on a
//! database's active updates, for the claims in [`super::claims`].

use super::super::exclusion::excludes;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// A key: its bytes, ordered byte-lexicographically.
pub(crate) struct Bytes(pub(crate) Vec<u8>);

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
pub(crate) const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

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

impl PartialEq for Bytes {
    fn eq(&self, other: &Self) -> bool {
        bytes_eq(&self.0, &other.0)
    }
}

impl PartialOrd for Bytes {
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
pub(crate) fn excluding(keys: &[Bytes], nexts: &[Bytes], query: &Bytes) -> usize {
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
pub(crate) fn excluded_by(keys: &[Bytes], nexts: &[Bytes], i: usize, query: &Bytes) -> bool {
    excludes(&keys[i], &nexts[i], query)
}
