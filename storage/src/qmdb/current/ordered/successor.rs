//! The cyclic successor of a key among an ordered database's active keys.
//!
//! This file has no dependencies, so `verification/qmdb` compiles it unchanged and proves in Lean
//! that it returns the index of the next key, which link repair (`any::batch::repair_links`)
//! writes as each active update's next key.

/// The index of the key that follows `key` within `keys` (sorted ascending and deduplicated):
/// the first key above `key`, or the first key of all when none is, so the result "cycles
/// around" past the last key.
///
/// # Panics
///
/// Panics if `keys` is empty.
// Aeneas has no model for `is_empty`.
#[allow(clippy::len_zero)]
pub(crate) fn next_index<K: PartialOrd>(key: &K, keys: &[K]) -> usize {
    if keys.len() == 0 {
        panic!("possible_next should not be empty");
    }
    // Binary search for the first key above `key`: every key below `lo` is at most `key`, and
    // every key from `hi` on is above it.
    let mut lo = 0;
    let mut hi = keys.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if *key < keys[mid] {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo < keys.len() { lo } else { 0 }
}
