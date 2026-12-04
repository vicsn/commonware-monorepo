//! What an ordered database's exclusion proofs guarantee, stated in Rust and proved in Lean.
//!
//! An ordered database's active updates each carry the next active key. [`model::linked`] says
//! those next keys form one cyclic, sorted list over exactly the active keys. [`claims`] states
//! what production's `excludes` (`exclusion.rs`), which
//! [`ExclusionProof::verify`](super::proof::ExclusionProof) runs on the update a proof opens,
//! guarantees about such a database. `verification/qmdb` compiles this module and `exclusion.rs`
//! unchanged, extracts them with Aeneas and proves that every function of [`claims`] returns
//! `true` on every input.
//!
//! An auditor reads [`claims`], with what an active key is, and [`model`], what a linked set of
//! updates is, the invariant production's link repair maintains but which is not extracted;
//! [`harness`] holds keys as byte strings in byte-lexicographic order, as production's keys are,
//! and runs `excludes` on them. That the database keeps its updates linked is not proved here; the
//! ordered fuzz target checks it.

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
#[path = "formal/model.rs"]
pub(crate) mod model;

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
            let keys: Vec<u8> = (0..6).filter(|k| mask >> k & 1 == 1).collect();
            if keys.len() > 4 {
                continue;
            }
            // The linked list, and one with its next keys rotated so it is not linked.
            for rotate in 1..3 {
                let updates: Vec<(Bytes, Bytes)> = keys
                    .iter()
                    .enumerate()
                    .map(|(i, &k)| (key(k), key(keys[(i + rotate) % keys.len()])))
                    .collect();
                for query in 0..7 {
                    assert!(claims::exclusion_complete(&updates, &key(query)));
                    for i in 0..=updates.len() {
                        assert!(claims::exclusion_sound(&updates, i, &key(query)));
                    }
                }
            }
        }
    }
}
