//! The claims about the chain of a translated key. Every function here returns `true` on every
//! input; Lean proves it for each function of this module, and fails if one is missing.
//!
//! Each claim holds for every chain, so for every way an adversary makes keys collide, and the
//! update and insert claims for every number of steps a caller takes before it writes.

use super::harness::{appended, chains, updated, values, visit};
use alloc::vec::Vec;
use terms::{same_values, too_long};

/// **Every value is visited.** (Safety.) On a chain whose inline value is `head` and whose overflow
/// values are `chain`, a `Cursor` visits exactly the values `Values`, which `get` iterates, yields,
/// in the same order, starting with the inline value, and writes the inline value back unchanged.
pub(crate) fn chain_visits(head: u64, chain: Vec<u64>) -> bool {
    if too_long(&chain) {
        return true;
    }
    let expected = values(Some(&head), &chains(chain.clone()));
    let walked = visit(head, chain);
    let mut back = expected.clone();
    back.push(head);
    expected.len() > 0 && expected[0] == head && same_values(&walked, &back)
}

/// **An update replaces one value.** (Safety.) A `Cursor` that steps to the `steps`-th value of a
/// chain and updates it to `new` leaves a chain whose values, as `Values` yields them, are the old
/// ones in the same order with that value replaced by `new`.
pub(crate) fn update_replaces(head: u64, chain: Vec<u64>, steps: usize, new: u64) -> bool {
    if too_long(&chain) || steps == 0 || steps > chain.len() + 1 {
        return true;
    }
    let mut expected = values(Some(&head), &chains(chain.clone()));
    expected[steps - 1] = new;
    match updated(head, chain, steps, new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}

/// **An insert appends.** (Safety.) A `Cursor` that steps past the last value of a chain and
/// inserts `new` leaves a chain whose values, as `Values` yields them, are the old ones in the same
/// order followed by `new`.
pub(crate) fn insert_appends(head: u64, chain: Vec<u64>, new: u64) -> bool {
    if too_long(&chain) {
        return true;
    }
    let mut expected = values(Some(&head), &chains(chain.clone()));
    expected.push(new);
    match appended(head, chain, new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}

/// The terms the claims are stated in. Lean checks every function of [`super`] as a claim, so
/// these live in a module of their own.
pub(crate) mod terms {
    /// Whether two lists of values are equal.
    pub(crate) fn same_values(a: &[u64], b: &[u64]) -> bool {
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

    /// Whether a chain of `chain.len()` overflow values, with its inline value and one more value, could
    /// not be held in a vector. Such a chain cannot exist in memory; excluding it keeps the claims'
    /// lists representable.
    pub(crate) const fn too_long(chain: &[u64]) -> bool {
        chain.len() > usize::MAX - 2
    }
}
