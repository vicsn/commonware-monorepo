//! What the chain of a translated key guarantees, stated in Rust and proved in Lean.
//!
//! Every key whose translated key is the same shares one chain: production's `Cursor` and `Values`
//! (`chain.rs`) walk and change it. [`harness`] runs them on one chain, held by the maps `Slot`
//! and `Chains` in place of the index's hash or tree map, and [`claims`] states what holds.
//! `verification/qmdb` compiles this module and `chain.rs` unchanged, extracts them to Lean with
//! Aeneas and proves that every function of [`claims`] returns `true` on every input.
//!
//! The claims range over every chain, so over every way an adversary makes keys collide, and over
//! every way a caller may drive the cursor: how many values it steps over before it updates one,
//! or that it steps past the last before it inserts. Production's callers (`any::Db::get_with_loc`,
//! `index_build::find_update_op` and `index_build::update_at_cursor`) choose those steps by
//! reading the operation at each location; that choice is not proved.
//!
//! An auditor reads [`claims`] and [`model`], the order in which a chain holds its values;
//! [`harness`] only runs production's code. The code uses explicit loops and matches, which
//! Aeneas translates without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::manual_map,
    clippy::single_match,
    clippy::len_zero
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/harness.rs"]
pub(crate) mod harness;
#[path = "formal/model.rs"]
pub(crate) mod model;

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
