//! What the encoding of a QMDB operation guarantees, stated in Rust and proved in Lean.
//!
//! Production writes every keyless operation through `operation/frame.rs`.
//! `environment::harness` renders an operation from the encodings of its parts (a value, a
//! floor) through the same functions, and `claims` states what holds about the result and what a
//! proof of an operation binds. `verification/merkle` compiles this module and `frame.rs`
//! unchanged, extracts them to Lean with Aeneas and proves that every function of `claims`
//! returns `true` on every input. Nothing is assumed about the codecs of the parts.
//!
//! An auditor reads `claims`, with its inputs and the terms it is stated in, `attacker`, the
//! proofs the adversary sends, and `frame.rs`; `environment` only runs production's code. With
//! the `fuzzing` feature, `fuzz` runs the claims on production's keyless operations and checks that
//! production writes the bytes `environment::harness` renders.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

#[path = "formal/attacker.rs"]
pub(crate) mod attacker;
#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/environment.rs"]
pub(crate) mod environment;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;

#[cfg(feature = "fuzzing")]
pub use fuzz::{
    Claim, check, encodes_fixed, encodes_variable, fixed_injective_claim, keyless_proof_claims,
    variable_injective_claim,
};
