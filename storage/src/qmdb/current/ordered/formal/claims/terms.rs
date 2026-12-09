//! The terms the claims are stated in. Lean checks every function of [`super`] as a claim, so
//! these live in a module of their own.

use super::super::{
    super::successor::next_index,
    environment::harness::{Key, bytes_lt},
};
use crate::formal_hash::bytes_eq;

/// Whether `key` is one of the active keys `keys`.
pub(crate) fn active(keys: &[Key], key: &Key) -> bool {
    let mut i = 0;
    while i < keys.len() {
        if bytes_eq(&keys[i].0, &key.0) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `keys` is strictly ascending, so its keys are distinct.
pub(crate) fn ascending(keys: &[Key]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !bytes_lt(&keys[i - 1].0, &keys[i].0) {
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
pub(crate) fn linked(keys: &[Key], nexts: &[Key]) -> bool {
    if nexts.len() != keys.len() || !ascending(keys) {
        return false;
    }
    let mut i = 0;
    while i < keys.len() {
        if !bytes_eq(&keys[next_index(&keys[i], keys)].0, &nexts[i].0) {
            return false;
        }
        i += 1;
    }
    true
}
