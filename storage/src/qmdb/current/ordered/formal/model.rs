//! What the active updates of an ordered database and their links are, which the claims in
//! [`super::claims`] are stated over.

use super::harness::{Bytes, bytes_eq, bytes_lt};

/// Whether `key` is the key of one of `updates`, the active updates as `(key, next key)`.
pub(crate) fn active(updates: &[(Bytes, Bytes)], key: &Bytes) -> bool {
    let mut i = 0;
    while i < updates.len() {
        if bytes_eq(&updates[i].0.0, &key.0) {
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
    bytes_lt(&key.0, &updates[i].0.0)
}

/// Of the updates at `current` and `i`, the index of the one whose key sorts first.
pub(crate) fn lower(updates: &[(Bytes, Bytes)], current: Option<usize>, i: usize) -> Option<usize> {
    match current {
        Some(c) => {
            if bytes_lt(&updates[c].0.0, &updates[i].0.0) {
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
        Some(s) => bytes_eq(&updates[s].0.0, &updates[i].1.0),
        None => false,
    }
}

/// Whether no update after index `i` has the key of the update at `i`.
pub(crate) fn unique_from(updates: &[(Bytes, Bytes)], i: usize) -> bool {
    let mut j = i + 1;
    while j < updates.len() {
        if bytes_eq(&updates[i].0.0, &updates[j].0.0) {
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
