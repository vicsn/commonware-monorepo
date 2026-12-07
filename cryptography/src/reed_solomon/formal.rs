//! What the GF(2^16) arithmetic of the Reed-Solomon codec guarantees, stated in Rust and proved
//! in Lean.
//!
//! Every engine multiplies field elements through the tables that `engine/field.rs` builds.
//! `verification/reed_solomon` compiles `engine/field.rs` and this module unchanged, extracts
//! them to Lean with Aeneas and proves that every function of [`claims`] returns `true` on every
//! input.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims. An auditor reads all of it.
//! - [`reference`]: the textbook definitions the claims compare production with: multiplication
//!   of polynomials over GF(2) modulo `GF_POLYNOMIAL`, and the change from Cantor-basis
//!   coordinates to polynomial coefficients, and the polynomials vanishing on the spans of the
//!   first basis elements. An auditor reads all of it.
//! - [`harness`]: plumbing that builds production's tables for the claims. It adds no assumption.
//! - [`model`]: shards of one field element each, on which the schedules of
//!   `engine/transform.rs` run as they do on production's chunks.
//! - [`model_rate`]: the same shards as the work buffer of the encoding and decoding schedules
//!   of `rate/schedule.rs`.
//!
//! The tests run every claim on production's functions.

#![allow(
    clippy::missing_const_for_fn,
    reason = "Claims and their harness run on arbitrary inputs, not at compile time."
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/harness.rs"]
pub(crate) mod harness;
#[path = "formal/model.rs"]
pub(crate) mod model;
#[path = "formal/model_rate.rs"]
pub(crate) mod model_rate;
#[path = "formal/reference.rs"]
pub(crate) mod reference;

#[cfg(all(test, feature = "std"))]
#[path = "formal/tests.rs"]
mod tests;
