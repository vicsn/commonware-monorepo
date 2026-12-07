//! Whether an ordered database's update proves a key's exclusion.
//!
//! This file has no dependencies, so `verification/qmdb` compiles it unchanged and proves in Lean
//! that, in a database whose next keys form the cyclic list of its active keys, an update that
//! [`excludes`] a key proves the key is not active, and every inactive key is excluded by exactly
//! one active update.

/// Whether the update of `key`, whose next active key is `next`, proves that `query` is not
/// active: `query` differs from `key` and lies in the cyclic span from `key` (included) to `next`
/// (excluded). A span whose `next` does not sort after `key` wraps past the largest key, and a
/// span from a key to itself holds every key.
#[allow(
    clippy::neg_cmp_op_on_partial_ord,
    reason = "For a partial order, not below the key differs from at least the key; the proof is stated over this."
)]
pub(crate) fn excludes<K: PartialOrd>(key: &K, next: &K, query: &K) -> bool {
    if query == key {
        return false;
    }
    let after_start = !(query < key);
    let before_end = query < next;
    if key < next {
        after_start && before_end
    } else {
        after_start || before_end
    }
}
