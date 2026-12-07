//! What the SAKE handshake guarantees, stated in Rust and proved in Lean.
//!
//! Production runs every step of the handshake through `rules.rs`, over abstract transcripts,
//! identities and key exchange. `verification/sake` compiles `rules.rs` and this module
//! unchanged, extracts them to Lean with Aeneas and proves that every function of [`claims`]
//! returns `true` on every input, for every implementation of its traits whose functions return.
//! The claims about single steps hold for every hash, and exhibit a collision where a hash with
//! collisions could break them. The claims about runs run the steps on a symbolic instance of the
//! traits, against an attacker who controls the network and the schedule and can compromise
//! identity keys and what a peer keeps between its steps.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims, and in [`claims::terms`] what they are stated in, such as which
//!   earlier event a claim asks for. An auditor reads all of it.
//! - [`model`]: the threat model, split by role: in [`model::terms`] the terms that stand for
//!   the values of a handshake, in [`model::instance`] the symbolic instance of production's
//!   traits that honest peers run on, in [`model::hashed`] the same instance comparing
//!   transcripts and confirmations by their digests under any hash, in [`model::attacker`] what
//!   the attacker computes from the terms it knows, and in [`model::trace`] runs of production's
//!   steps against it and what a run records. These are the assumptions the claims rest on, so an
//!   auditor reads all of it.
//! - [`harness`]: plumbing that packages single steps for the claims, and the searches for the
//!   collisions they report. It adds no assumption.
//!
//! The tests run the claims on small runs, and run production's public steps (BLAKE3, X25519 and
//! Ed25519) beside the hashed instance to check that both accept and reject the same messages
//! for the same reason.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::redundant_pattern_matching,
    clippy::vec_init_then_push
)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/harness.rs"]
pub(crate) mod harness;
#[path = "formal/model.rs"]
pub(crate) mod model;

#[cfg(all(test, feature = "std"))]
#[path = "formal/tests.rs"]
mod tests;
