//! What an ordered database's exclusion proofs guarantee, stated in Rust and proved in Lean.
//!
//! An ordered database's active updates each carry the next active key. [`linked`] says those next
//! keys form one cyclic, sorted list over exactly the active keys. [`claims`] states what production's
//! [`excludes`] (`exclusion.rs`), which [`ExclusionProof::verify`](super::proof::ExclusionProof)
//! runs on the update a proof opens, guarantees about such a database. `verification/qmdb` compiles
//! this module and `exclusion.rs` unchanged, extracts them with Aeneas and proves that every function
//! of [`claims`] returns `true` on every input.
//!
//! Keys are byte strings ([`Bytes`]) in byte-lexicographic order, as production's keys are. That the
//! database keeps its updates linked is not proved here; the ordered fuzz target checks it.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::len_zero, clippy::non_canonical_partial_ord_impl)]

#[path = "spec/claims.rs"]
pub(crate) mod claims;

use super::exclusion::excludes;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// A key: its bytes, ordered byte-lexicographically.
pub(crate) struct Bytes(pub(crate) Vec<u8>);

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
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
pub(crate) fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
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

/// Whether `key` is the key of one of `updates`, the active updates as `(key, next key)`.
pub(crate) fn active(updates: &[(Bytes, Bytes)], key: &Bytes) -> bool {
    let mut i = 0;
    while i < updates.len() {
        if bytes_eq(&updates[i].0 .0, &key.0) {
            return true;
        }
        i += 1;
    }
    false
}

/// The index of the update with the next key, cyclically, after `key` among the keys of `updates`:
/// the smallest key above `key`, or the smallest of all when none is. `None` if there are none.
pub(crate) fn successor(updates: &[(Bytes, Bytes)], key: &Bytes) -> Option<usize> {
    let mut above: Option<usize> = None;
    let mut least: Option<usize> = None;
    let mut i = 0;
    while i < updates.len() {
        if is_above(updates, i, key) {
            above = lower(updates, above, i);
        }
        least = lower(updates, least, i);
        i += 1;
    }
    match above {
        Some(a) => Some(a),
        None => least,
    }
}

/// Whether the key of the update at `i` sorts after `key`.
pub(crate) fn is_above(updates: &[(Bytes, Bytes)], i: usize, key: &Bytes) -> bool {
    bytes_lt(&key.0, &updates[i].0 .0)
}

/// Of the updates at `current` and `i`, the index of the one whose key sorts first.
pub(crate) fn lower(updates: &[(Bytes, Bytes)], current: Option<usize>, i: usize) -> Option<usize> {
    match current {
        Some(c) => {
            if bytes_lt(&updates[c].0 .0, &updates[i].0 .0) {
                Some(c)
            } else {
                Some(i)
            }
        }
        None => Some(i),
    }
}

/// Whether the update at `i` has a next key that is the next active key after its own.
pub(crate) fn links(updates: &[(Bytes, Bytes)], i: usize) -> bool {
    match successor(updates, &updates[i].0) {
        Some(s) => bytes_eq(&updates[s].0 .0, &updates[i].1 .0),
        None => false,
    }
}

/// Whether no update after index `i` has the key of the update at `i`.
pub(crate) fn unique_from(updates: &[(Bytes, Bytes)], i: usize) -> bool {
    let mut j = i + 1;
    while j < updates.len() {
        if bytes_eq(&updates[i].0 .0, &updates[j].0 .0) {
            return false;
        }
        j += 1;
    }
    true
}

/// The linked-list invariant: the active keys are distinct, and every active update's next key is
/// the next active key after its own, cyclically, wrapping from the largest to the smallest.
pub(crate) fn linked(updates: &[(Bytes, Bytes)]) -> bool {
    let mut i = 0;
    while i < updates.len() {
        if !unique_from(updates, i) || !links(updates, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// How many of `updates` exclude `query` by production's [`excludes`].
pub(crate) fn excluding(updates: &[(Bytes, Bytes)], query: &Bytes) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < updates.len() {
        if excluded_by(updates, i, query) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Whether the update at `i` excludes `query` by production's [`excludes`].
pub(crate) fn excluded_by(updates: &[(Bytes, Bytes)], i: usize, query: &Bytes) -> bool {
    excludes(&updates[i].0, &updates[i].1, query)
}

#[cfg(test)]
mod tests {
    use super::{Bytes, claims};
    use alloc::{vec, vec::Vec};

    fn key(k: u8) -> Bytes {
        Bytes(vec![k])
    }

    /// The claims that Lean proves hold for every linked set of up to four active keys among six,
    /// every query, and every update index, and on unlinked sets.
    #[test]
    fn claims_hold_on_small_databases() {
        for mask in 0u32..1 << 6 {
            let keys: Vec<u8> = (0..6).filter(|k| mask >> k & 1 == 1).collect();
            if keys.len() > 4 {
                continue;
            }
            // The linked list, and one with its next keys rotated so it is not linked.
            for rotate in 1..3 {
                let updates: Vec<(Bytes, Bytes)> = keys
                    .iter()
                    .enumerate()
                    .map(|(i, &k)| (key(k), key(keys[(i + rotate) % keys.len()])))
                    .collect();
                for query in 0..7 {
                    assert!(claims::exclusion_complete(&updates, &key(query)));
                    for i in 0..=updates.len() {
                        assert!(claims::exclusion_sound(&updates, i, &key(query)));
                    }
                }
            }
        }
    }
}
