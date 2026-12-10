//! Runs the claims on production's `Cursor` and `Values`.

use super::{
    super::chain::Tally,
    claims::{
        self,
        inputs::{Chain, InsertAppends, UpdateReplaces},
    },
};
use alloc::vec::Vec;
use core::cell::Cell;

/// Metrics that count the values added, to check that an insert adds one.
#[derive(Clone, Copy)]
struct Added<'a>(&'a Cell<u64>);

impl Tally for Added<'_> {
    fn item_added(&self) {
        self.0.set(self.0.get() + 1);
    }

    fn item_removed(&self) {}

    fn key_removed(&self) {}
}

/// The claims that Lean proves hold on every chain of up to five locations, every number of steps
/// and every new value.
#[test]
fn claims_hold_on_small_chains() {
    for len in 0..5usize {
        for start in 0..6u64 {
            let chain = || Chain {
                head: start,
                chain: (0..len as u64)
                    .map(|i| (start + i + 1) % 6)
                    .collect::<Vec<u64>>(),
            };
            let added = Cell::new(0);
            let tally = Added(&added);
            assert!(claims::chain_visits(&tally, &chain()));
            for new in 0..7 {
                let before = added.get();
                assert!(claims::insert_appends(
                    &tally,
                    &InsertAppends {
                        chain: chain(),
                        new
                    }
                ));
                assert_eq!(added.get(), before + 1);
                for steps in 0..len + 3 {
                    assert!(claims::update_replaces(
                        &tally,
                        &UpdateReplaces {
                            chain: chain(),
                            steps,
                            new
                        }
                    ));
                }
            }
        }
    }
}
