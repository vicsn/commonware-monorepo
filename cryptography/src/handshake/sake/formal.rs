//! What the SAKE handshake guarantees, stated in Rust and proved in Lean.
//!
//! Production runs every step of the handshake through `rules.rs`, over abstract transcripts,
//! identities and key exchange. `verification/sake` compiles `rules.rs` and this module
//! unchanged, extracts them to Lean with Aeneas and proves that every function of [`claims`]
//! returns `true` on every input, for every implementation of its traits whose functions return.
//! Most claims run the steps on a symbolic instance of the traits, against an attacker who
//! controls the network and the schedule and can compromise identity keys and what a peer keeps
//! between its steps.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims, and in [`claims::terms`] what they are stated in, such as which
//!   earlier event a claim asks for. An auditor reads all of it.
//! - [`model`]: the symbolic model: the terms that stand for the values of a handshake, and what
//!   the attacker computes from the terms it knows. These are the cryptographic assumptions, so an
//!   auditor reads all of it.
//! - [`harness`]: the symbolic instance of production's traits, and runs of production's steps
//!   on it: the actions the attacker chooses, and what a run records. The claims about runs are
//!   stated over what a run records, so an auditor reads it too.
//!
//! The tests run the claims on small runs, and run production's public steps (BLAKE3, X25519 and
//! Ed25519) beside the symbolic instance to check that both accept and reject the same messages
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
