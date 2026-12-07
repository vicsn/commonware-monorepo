//! What the Reed-Solomon scheme guarantees, stated in Rust and proved in Lean.
//!
//! Production encodes, checks and decodes through `rules.rs`, over an abstract erasure code and
//! vector commitment. `verification/coding` compiles `rules.rs` and this module unchanged,
//! extracts them to Lean with Aeneas and proves that every function of [`claims`] returns
//! `true` on every input, for every implementation of its traits whose functions return.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims, and in [`claims::terms`] what they are stated in, such as what a
//!   collision is. An auditor reads all of it.
//! - [`model`]: the instance of production's `Backend` the claims run on: any hash function,
//!   any vector commitment, and an erasure code given as a table of codewords. These are the
//!   assumptions the claims rest on, so an auditor reads all of it.
//! - [`harness`]: plumbing that checks lists of shards for the claims. It adds no assumption.
//!
//! The tests run the claims on SHA-256, production's BMT and tables of production's
//! Reed-Solomon codewords, and compare the model's decisions with production's decode.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::needless_range_loop
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/harness.rs"]
pub(crate) mod harness;
#[path = "formal/model.rs"]
pub(crate) mod model;

#[cfg(test)]
#[path = "formal/tests.rs"]
mod tests;
