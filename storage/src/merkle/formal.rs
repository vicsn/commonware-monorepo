//! What Merkle verification guarantees, stated in Rust and proved in Lean.
//!
//! Production verifies ranges, a single element included, with `proof/range.rs` and multi-proofs
//! with `proof/multi.rs`; `proof/element.rs` holds the single-element reconstruction the
//! single-element claims are stated over. Reads through a merkleized batch and its application
//! run `overlay.rs`. `verification/merkle` compiles this module and those files unchanged,
//! extracts them to Lean with Aeneas and proves that every function of [`claims`] returns `true`
//! on every input, for every implementation of its traits ([`Nodes`], and `AsRef<[u8]>` for
//! digests) whose functions return. Digests are compared by their bytes, so
//! nothing is assumed about their `==`, and the hash is not assumed collision resistant.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims, and in [`claims::terms`] what they are stated in, such as what a
//!   collision is. An auditor reads all of it.
//! - [`model`]: the honest structure, which production computes in code that is not extracted.
//!   The completeness claims are stated over it, so an auditor reads it too.
//! - [`harness`]: production's code run for the claims, such as `reconstruct` on one peak. The
//!   claims hold for every implementation of [`Nodes`], so it needs little review, except
//!   `Plain` and `Changes`: the vectors `overlay_matches_apply` is stated over, which an auditor
//!   compares with `Mem` and a batch's records.
//! - [`extract`]: the searches that find the collisions the claims report. It needs no review: a
//!   claim returns `true` only if `is_collision` accepts what they find.
//!
//! With the `fuzzing` feature, `fuzz` runs the claims on production's MMR and MMB. The claims
//! hold for every geometry, so they cover every Merkle family.
//!
//! [`Nodes`]: super::proof::element::Nodes

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::manual_map,
    clippy::redundant_pattern_matching
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/extract.rs"]
pub(crate) mod extract;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;
#[path = "formal/harness.rs"]
pub(crate) mod harness;
#[path = "formal/model.rs"]
pub(crate) mod model;

#[cfg(feature = "fuzzing")]
pub use fuzz::{
    check_multi_claims, check_multi_completeness, check_multi_verifier, check_overlay_claims,
    check_range_claims, multi_completeness_applies,
};
