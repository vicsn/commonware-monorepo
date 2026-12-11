//! Claims about [`resolve_range`](super::resolve_range), proved in Lean for every input.
//!
//! Each claim is a function that returns `true`. The extractor in `verification/extractor`
//! turns it into a Lean definition beside the production code it calls, and
//! `verification/lean/Commonware/Claims` proves that it returns `true` for every input and
//! every world, without a panic.

// Only the extractor and the fuzzers call the claims.
#![allow(dead_code)]

#[path = "formal/claims.rs"]
mod claims;

#[cfg(test)]
#[path = "formal/tests.rs"]
mod tests;
