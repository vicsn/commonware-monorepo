//! The order in which a chain holds its values, which the claims in [`super::claims`] compare the
//! cursor and iterator with.

use alloc::vec::Vec;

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
