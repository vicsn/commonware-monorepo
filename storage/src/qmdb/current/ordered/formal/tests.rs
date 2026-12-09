//! Runs the claims on production's `excludes` and `next_index`.

use super::{
    claims::{
        self,
        inputs::{ExclusionComplete, ExclusionSound, Ordered},
    },
    environment::harness::Key,
};
use alloc::{vec, vec::Vec};

fn key(k: u8) -> Key {
    Key(vec![k])
}

fn keys(picked: &[u8]) -> Vec<Key> {
    picked.iter().map(|&k| key(k)).collect()
}

/// The claims that Lean proves hold for every linked set of up to four active keys among six,
/// every query, and every update index, and on unlinked sets.
#[test]
fn claims_hold_on_small_databases() {
    for mask in 0u32..1 << 6 {
        let picked: Vec<u8> = (0..6).filter(|k| mask >> k & 1 == 1).collect();
        if picked.len() > 4 {
            continue;
        }
        // The linked list, and one with its next keys rotated so it is not linked.
        for rotate in 1..3 {
            let next: Vec<u8> = (0..picked.len())
                .map(|i| picked[(i + rotate) % picked.len()])
                .collect();
            let state = || Ordered {
                keys: keys(&picked),
                nexts: keys(&next),
            };
            assert_eq!(
                claims::terms::linked(&state().keys, &state().nexts),
                rotate == 1 || picked.len() <= 1
            );
            for query in 0..7 {
                assert!(claims::exclusion_complete(&ExclusionComplete {
                    state: state(),
                    query: key(query),
                }));
                for i in 0..=picked.len() {
                    assert!(claims::exclusion_sound(&ExclusionSound {
                        state: state(),
                        i,
                        query: key(query),
                    }));
                }
            }
        }
    }
}
