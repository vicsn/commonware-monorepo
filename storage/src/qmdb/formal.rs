//! What the encoding of a QMDB operation guarantees, stated in Rust and proved in Lean.
//!
//! Production writes every keyless operation through `operation/frame.rs`. [`harness`] renders
//! an operation from the encodings of its parts (a value, a floor) through the same functions, and
//! [`claims`] states what holds about the result and what a proof of an operation binds.
//! `verification/merkle` compiles this module and `frame.rs` unchanged, extracts them to Lean
//! with Aeneas and proves that every function of [`claims`] returns `true` on every input.
//! Nothing is assumed about the codecs of the parts.
//!
//! An auditor reads [`claims`], with the terms it is stated in, and `frame.rs`; [`harness`] only
//! runs production's code. With the `fuzzing` feature, `fuzz` runs the claims on production's
//! keyless operations and checks that production writes the bytes [`harness`] renders.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;
#[path = "formal/harness.rs"]
pub(crate) mod harness;

#[cfg(feature = "fuzzing")]
pub use fuzz::{check_keyless_encoding, check_keyless_fixed_encoding, check_keyless_proof};
