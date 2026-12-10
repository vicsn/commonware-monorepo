//! The terms the claims are stated in. Lean checks every function of [`super`] as a claim, so
//! these live in a module of their own.

use super::super::super::successor::next_index;

/// Whether `key` is one of the active keys `keys`.
pub(crate) const fn active(keys: &[u64], key: u64) -> bool {
    let mut i = 0;
    while i < keys.len() {
        if keys[i] == key {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `keys` is strictly ascending, so its keys are distinct.
pub(crate) const fn ascending(keys: &[u64]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if keys[i - 1] >= keys[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the active updates, the key `keys[i]` with next key `nexts[i]`, are linked as
/// link repair (`any::batch::repair_links`) links them: the keys are strictly ascending and
/// every next key is the key that production's `next_index` picks after the update's own,
/// so the next keys form one cyclic, sorted list over exactly the active keys.
pub(crate) fn linked(keys: &[u64], nexts: &[u64]) -> bool {
    if nexts.len() != keys.len() || !ascending(keys) {
        return false;
    }
    let mut i = 0;
    while i < keys.len() {
        if keys[next_index(&keys[i], keys)] != nexts[i] {
            return false;
        }
        i += 1;
    }
    true
}
