//! Executable claims about the Simplex voter and batcher.

#[path = "formal/claims.rs"]
pub mod claims;
#[path = "formal/environment.rs"]
pub mod environment;

#[cfg(feature = "arbitrary")]
#[path = "formal/fuzz.rs"]
pub mod fuzz;

#[cfg(test)]
#[path = "formal/tests.rs"]
pub mod tests;
