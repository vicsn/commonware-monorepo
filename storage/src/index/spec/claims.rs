//! The claims about the chain of a translated key. Every function here returns `true` on every
//! input; Lean proves it for each function of this module, and fails if one is missing.
//!
//! Each claim holds for every chain, so for every way an adversary makes keys collide, and the
//! update and insert claims for every number of steps a caller takes before it writes.

use super::{appended, order, same_values, too_long, updated, values, visit};
use alloc::vec::Vec;

/// **Every value is visited.** On a chain whose inline value is `head` and whose overflow values
/// are `chain`, a [`Cursor`](super::Cursor) visits every value once, the inline value first and
/// then the overflow values newest first, and writes the inline value back unchanged; [`Values`]
/// (super::Values), which `get` iterates, yields the same values in the same order.
pub(crate) fn chain_visits(head: u64, chain: Vec<u64>) -> bool {
    if too_long(&chain) {
        return true;
    }
    let expected = order(head, &chain);
    let walked = visit(head, chain.clone());
    let mut back = expected.clone();
    back.push(head);
    same_values(&walked, &back)
        && same_values(&values(Some(&head), &super::chains(chain)), &expected)
}

/// **An update replaces one value.** A [`Cursor`](super::Cursor) that steps to the `steps`-th
/// value of a chain and updates it to `new` leaves a chain whose values, as [`Values`]
/// (super::Values) yields them, are the old ones in the same order with that value replaced by
/// `new`.
pub(crate) fn update_replaces(head: u64, chain: Vec<u64>, steps: usize, new: u64) -> bool {
    if too_long(&chain) || steps == 0 || steps > chain.len() + 1 {
        return true;
    }
    let mut expected = order(head, &chain);
    expected[steps - 1] = new;
    match updated(head, chain, steps, new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}

/// **An insert appends.** A [`Cursor`](super::Cursor) that steps past the last value of a chain
/// and inserts `new` leaves a chain whose values, as [`Values`](super::Values) yields them, are
/// the old ones in the same order followed by `new`.
pub(crate) fn insert_appends(head: u64, chain: Vec<u64>, new: u64) -> bool {
    if too_long(&chain) {
        return true;
    }
    let mut expected = order(head, &chain);
    expected.push(new);
    match appended(head, chain, new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}
