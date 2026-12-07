//! Runs production's `Cursor` and `Values` on one chain for the claims in [`super::claims`]: maps
//! that hold one translated key's chain, and the loops that drive the cursor and iterator. The
//! claims hold for every chain and every number of steps, so this needs little review.

use super::super::chain::{Cursor, IndexEntry, OverflowMap, Tally, Values};
use alloc::vec::Vec;

/// An index entry that owns its inline value, for one translated key.
pub(crate) struct Slot {
    value: u64,
}

impl IndexEntry<u64> for Slot {
    type Key = ();

    fn key(&self) -> &() {
        &()
    }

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
