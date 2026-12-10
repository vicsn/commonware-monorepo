//! What Merkle verification guarantees, stated in Rust and proved in Lean.
//!
//! Production verifies ranges, a single element included, with `proof/range.rs` and multi-proofs
//! with `proof/multi.rs`; `proof/element.rs` holds the single-element reconstruction the
//! single-element claims are stated over. `verification/merkle` compiles this module and those
//! files unchanged, extracts them to Lean with Aeneas and proves that every function of
//! `claims` returns `true` on every input, for every implementation of its traits (`Nodes`,
//! and `AsRef<[u8]>` for digests and elements) whose functions return. Digests are compared by
//! their bytes, so nothing is assumed about their `==`, and the hash is not assumed collision
//! resistant.
//!
//! The module is split by how much review each part needs:
//!
//! - `claims`: the claims, their inputs in `claims::inputs`, and in `claims::terms` what they
//!   are stated in, such as what a collision is. An auditor reads all of it.
//! - `attacker`: the openings and proofs the adversary sends, which bound what the binding claims
//!   quantify over. An auditor reads all of it.
//! - `environment`: what the claims run on. Its `environment::model` is the honest structure,
//!   which production computes in code that is not extracted, and the trusted shape of a peak;
//!   the completeness claims are stated over it, so an auditor reads it too. Its
//!   `environment::harness` runs production's code for the claims, over a `Nodes` with
//!   production's single-element layout; the claims hold for every implementation of `Nodes`, so
//!   it needs little review. Its
//!   `environment::extract` holds the searches that find the collisions the claims report, which
//!   need no review: a claim returns `true` only if `is_collision` accepts what they find.
//!
//! With the `fuzzing` feature, `fuzz` runs the claims on production's MMR and MMB, and `tests`
//! runs them in unit tests. The claims hold for every geometry, so they cover every Merkle family.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::manual_map,
    clippy::len_zero
)]

#[path = "formal/attacker.rs"]
pub(crate) mod attacker;
#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/environment.rs"]
pub(crate) mod environment;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;
#[cfg(all(test, feature = "fuzzing"))]
#[path = "formal/tests.rs"]
mod tests;

#[cfg(feature = "fuzzing")]
pub use fuzz::{
    Claim, check, check_multi_verifier, check_range_verifier, honest_opening, honest_peak,
    multi_binding_claim, multi_completeness_applies, multi_completeness_claim, multi_proof,
    opening, range_claims, range_proof,
};
