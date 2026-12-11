//! The claims run on production, on the boundary values and on a spread of lengths.

use super::claims::{inputs::{Bounds, Len}, *};

#[test]
fn claims_return_true() {
    let edges = [0, 1, 2, 7, 8, usize::MAX - 1, usize::MAX];
    for &len in &edges {
        assert!(resolve_range_full(&Len { len }));
        for &start in &edges {
            for &end in &edges {
                let input = Bounds { len, start, end };
                assert!(resolve_range_exact(&input));
                assert!(resolve_range_from(&input));
            }
        }
    }
}
