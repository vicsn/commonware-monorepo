//! Runs the claims on production's `Cursor` and `Values`.

use super::claims::{
    self,
    inputs::{Chain, InsertAppends, UpdateReplaces},
};
use alloc::vec::Vec;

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
            assert!(claims::chain_visits(&chain()));
            for new in 0..7 {
                assert!(claims::insert_appends(&InsertAppends {
                    chain: chain(),
                    new
                }));
                for steps in 0..len + 3 {
                    assert!(claims::update_replaces(&UpdateReplaces {
                        chain: chain(),
                        steps,
                        new
                    }));
                }
            }
        }
    }
}
