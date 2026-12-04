//! What the chain of a translated key guarantees, stated in Rust and proved in Lean.
//!
//! Every key whose translated key is the same shares one chain: production's [`Cursor`] and
//! [`Values`] (`chain.rs`) walk and change it. This module runs them on one chain, held by the
//! model maps [`Slot`] and [`Chains`] in place of the index's hash or tree map, and [`claims`]
//! states what holds. `verification/qmdb` compiles this module and `chain.rs` unchanged, extracts
//! them to Lean with Aeneas and proves that every function of [`claims`] returns `true` on every
//! input.
//!
//! A location's key is `keys[location]`, so the claims hold for every way an adversary makes keys
//! collide: they range over every chain of locations and every assignment of keys to them.
//! The claims state what the cursor and iterator do for every way a caller may drive them: how
//! many values a cursor steps over before it updates one, or that it steps past the last before it
//! inserts. Production's callers (`any::Db::get_with_loc`, `index_build::find_update_op` and
//! `index_build::update_at_cursor`) choose those steps by reading the operation at each location;
//! that choice is not proved. The code uses explicit loops and matches, which Aeneas translates
//! without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::manual_map,
    clippy::single_match,
    clippy::len_zero
)]

#[path = "spec/claims.rs"]
pub(crate) mod claims;

use super::chain::{Cursor, IndexEntry, OverflowMap, Tally, Values};
use alloc::vec::Vec;

/// An index entry that owns its inline value, for one translated key.
pub(crate) struct Slot {
    value: u64,
}

impl IndexEntry<u64> for Slot {
    type Key = ();

    fn key(&self) {}

    fn get(&self) -> &u64 {
        &self.value
    }

    fn get_mut(&mut self) -> &mut u64 {
        &mut self.value
    }

    fn remove(self) {}
}

/// The overflow values of one translated key, oldest first, or `None` if it has none.
pub(crate) struct Chains {
    chain: Option<Vec<u64>>,
}

impl OverflowMap<(), u64> for Chains {
    fn is_empty(&self) -> bool {
        self.chain.is_none()
    }

    fn take(&mut self, _: &()) -> Vec<u64> {
        match self.chain.take() {
            Some(chain) => chain,
            None => Vec::new(),
        }
    }

    fn put(&mut self, _: (), chain: Vec<u64>) {
        self.chain = Some(chain);
    }

    fn chain(&self, _: &()) -> &[u64] {
        match &self.chain {
            Some(chain) => chain,
            None => &[],
        }
    }
}

/// Metrics that count nothing.
pub(crate) struct Uncounted;

impl Tally for Uncounted {
    fn item_added(&self) {}

    fn item_removed(&self) {}

    fn key_removed(&self) {}
}

/// The overflow map holding `chain` as the key's overflow values, as the index stores them: none
/// when it is empty.
pub(crate) fn chains(chain: Vec<u64>) -> Chains {
    if chain.len() == 0 {
        Chains { chain: None }
    } else {
        Chains { chain: Some(chain) }
    }
}

/// The chain as a list: the inline value `head`, then the overflow values `chain` newest first.
pub(crate) fn order(head: u64, chain: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    out.push(head);
    let mut i = chain.len();
    while i > 0 {
        i -= 1;
        out.push(chain[i]);
    }
    out
}

/// The values a [`Cursor`] visits on the chain of `head` and `chain`, from its first `next()`
/// until it returns `None`, followed by the inline value the cursor writes back.
pub(crate) fn visit(head: u64, chain: Vec<u64>) -> Vec<u64> {
    let mut overflow = chains(chain);
    let mut seen = Vec::new();
    {
        let mut cursor = Cursor::new(Slot { value: head }, &mut overflow, Uncounted);
        let mut walking = true;
        while walking {
            match cursor.next() {
                Some(value) => seen.push(*value),
                None => walking = false,
            }
        }
        cursor.finish();
        match cursor.take_entry() {
            Some(entry) => seen.push(entry.value),
            None => {}
        }
    }
    seen
}

/// The values [`Values`] yields for a key whose inline value is `head`, until it returns `None`.
pub(crate) fn values(head: Option<&u64>, overflow: &Chains) -> Vec<u64> {
    let mut seen = Vec::new();
    let mut values = Values::new(head, overflow, ());
    let mut walking = true;
    while walking {
        match values.next_value() {
            Some(value) => seen.push(*value),
            None => walking = false,
        }
    }
    seen
}

/// The chain a [`Cursor`] on the chain of `head` and `chain` leaves after `next()` returns a value
/// `steps` times, `update(new)` replaces the last of them and `finish()` writes the chain back:
/// its inline value, if the entry remains, and its overflow values. `steps` must be at least one
/// and at most the number of values, or `update` panics.
pub(crate) fn updated(head: u64, chain: Vec<u64>, steps: usize, new: u64) -> (Option<u64>, Chains) {
    let mut overflow = chains(chain);
    let mut written = None;
    {
        let mut cursor = Cursor::new(Slot { value: head }, &mut overflow, Uncounted);
        let mut stepped = 0;
        while stepped < steps {
            match cursor.next() {
                Some(_) => stepped += 1,
                None => stepped = steps,
            }
        }
        cursor.update(new);
        cursor.finish();
        match cursor.take_entry() {
            Some(entry) => written = Some(entry.value),
            None => {}
        }
    }
    (written, overflow)
}

/// The chain a [`Cursor`] on the chain of `head` and `chain` leaves after `next()` returns
/// `None`, `insert(new)` appends `new` and `finish()` writes the chain back: its inline value, if
/// the entry remains, and its overflow values.
pub(crate) fn appended(head: u64, chain: Vec<u64>, new: u64) -> (Option<u64>, Chains) {
    let mut overflow = chains(chain);
    let mut written = None;
    {
        let mut cursor = Cursor::new(Slot { value: head }, &mut overflow, Uncounted);
        let mut walking = true;
        while walking {
            match cursor.next() {
                Some(_) => {}
                None => walking = false,
            }
        }
        cursor.insert(new);
        cursor.finish();
        match cursor.take_entry() {
            Some(entry) => written = Some(entry.value),
            None => {}
        }
    }
    (written, overflow)
}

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

#[cfg(test)]
mod tests {
    use super::claims;
    use alloc::vec::Vec;

    /// The claims that Lean proves hold on every chain of up to five locations, every number of
    /// steps and every new value.
    #[test]
    fn claims_hold_on_small_chains() {
        for len in 0..5usize {
            for start in 0..6u64 {
                let chain: Vec<u64> = (0..len as u64).map(|i| (start + i + 1) % 6).collect();
                assert!(claims::chain_visits(start, chain.clone()));
                for new in 0..7 {
                    assert!(claims::insert_appends(start, chain.clone(), new));
                    for steps in 0..len + 3 {
                        assert!(claims::update_replaces(start, chain.clone(), steps, new));
                    }
                }
            }
        }
    }
}
