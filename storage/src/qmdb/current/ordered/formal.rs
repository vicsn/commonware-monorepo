//! What an ordered database's exclusion proofs guarantee, stated in Rust and proved in Lean.
//!
//! An ordered database's active updates each carry the next active key. [`claims::terms::linked`]
//! says each is the key production's `next_index` (`successor.rs`), which link repair runs,
//! picks after the update's own among the sorted active keys. [`claims`] states what production's
//! `excludes` (`exclusion.rs`), which
//! [`ExclusionProof::verify`](super::proof::ExclusionProof) runs on the update a proof opens,
//! guarantees about such a database. `verification/qmdb` compiles this module, `exclusion.rs` and
//! `successor.rs` unchanged, extracts them with Aeneas and proves that every function of [`claims`] returns
//! `true` on every input.
//!
//! An auditor reads [`claims`], with what an active key and a linked set of updates are;
//! [`harness`] holds keys as byte strings in byte-lexicographic order, as production's keys are,
//! and runs `excludes` on them. That link repair gives every rewritten update the next key
//! `next_index` picks, and so keeps the updates linked, is not proved here; the ordered fuzz
//! target checks it.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::len_zero,
    clippy::non_canonical_partial_ord_impl
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/harness.rs"]
pub(crate) mod harness;

#[cfg(test)]
mod tests {
    use super::{claims, harness::Bytes};
    use alloc::{vec, vec::Vec};

    fn key(k: u8) -> Bytes {
        Bytes(vec![k])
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
            let keys: Vec<Bytes> = picked.iter().map(|&k| key(k)).collect();
            // The linked list, and one with its next keys rotated so it is not linked.
            for rotate in 1..3 {
                let nexts: Vec<Bytes> = (0..picked.len())
                    .map(|i| key(picked[(i + rotate) % picked.len()]))
                    .collect();
                assert_eq!(
                    claims::terms::linked(&keys, &nexts),
                    rotate == 1 || picked.len() <= 1
                );
                for query in 0..7 {
                    assert!(claims::exclusion_complete(&keys, &nexts, &key(query)));
                    for i in 0..=keys.len() {
                        assert!(claims::exclusion_sound(&keys, &nexts, i, &key(query)));
                    }
                }
            }
        }
    }
}
