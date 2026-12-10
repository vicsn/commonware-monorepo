//! What an ordered database's exclusion proofs guarantee, stated in Rust and proved in Lean.
//!
//! An ordered database's active updates each carry the next active key. `claims::terms::linked`
//! says each is the key production's `next_index` (`successor.rs`), which link repair runs,
//! picks after the update's own among the sorted active keys. `claims` states what production's
//! `excludes` (`exclusion.rs`), which
//! [`ExclusionProof::verify`](super::proof::ExclusionProof) runs on the update a proof opens,
//! guarantees about such a database. `verification/qmdb` compiles this module, `exclusion.rs` and
//! `successor.rs` unchanged, extracts them with Aeneas and proves that every function of
//! `claims` returns `true` on every input.
//!
//! An auditor reads `claims`, with what an active key and a linked set of updates are
//! (`claims::terms`); `environment::harness` only runs `excludes` on each update. That link
//! repair gives every rewritten update the next key `next_index` picks, and so keeps the updates
//! linked, is not proved here; the ordered fuzz target checks it.
//!
//! The claims take keys as `u64`. `excludes` and `next_index` are generic over `K: PartialOrd`
//! and only compare keys with `==` and `<`, so what they return on a set of keys depends only on
//! how those keys are ordered. Any set of at most 2^64 keys under a strict total order, such as
//! production's fixed-size keys in byte order, maps to `u64` keys in the same order, so the claims
//! carry over to it. That transfer is argued here, not proved in Lean.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::len_zero)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/environment.rs"]
pub(crate) mod environment;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;
#[cfg(test)]
#[path = "formal/tests.rs"]
mod tests;

#[cfg(feature = "fuzzing")]
pub use fuzz::{Claim, check};
