//! What production's floor walk guarantees, stated in Rust and proved in Lean.
//!
//! `claims` states what the methods of `Walk` (`walk.rs`) guarantee together when a driver
//! calls them, and `environment::harness` is that driver. `verification/qmdb` compiles this
//! module and `walk.rs` unchanged, extracts them to Lean with Aeneas and proves that every
//! function of `claims` returns `true` on every input. An auditor reads only Rust: this file,
//! `claims` (with `claims::terms`), `environment::harness` and `walk.rs`.
//!
//! The claim `claims::walk_keeps_floor` gives the floor invariant: the floor a walk reaches lies
//! in `floor..=tip` and at or below every active update it did not decide. When the active updates
//! all lie below the walk's end, it also says the walk decides exactly the updates
//! `Walk::reachable` counts, unless a policy stops it sooner.
//! `environment::harness::drive` calls the methods as the drivers in `any`'s batch and in
//! `store` do, which is not proved:
//!
//! - It starts the walk with `Walk::new` from a floor at or below every active update.
//! - It calls `Walk::reach` with the active updates in ascending order, each below `end`,
//!   skipping none, and stops once `reach` returns `false` or a policy stops.
//! - It calls `Walk::decide` only right after `reach` returned `true`, while entries remain.
//! - It calls `Walk::exhaust` only when no active update remains in `floor..end`.
//!
//! A batch reads the active updates in rounds; `environment::harness::drive` visits them in the
//! same order, which is all the rules above depend on. The rest of what the methods do, such as
//! the entries and skips each spends, is proved in Lean as lemmas of the claim.

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/environment.rs"]
pub(crate) mod environment;
#[cfg(feature = "fuzzing")]
#[path = "formal/fuzz.rs"]
mod fuzz;
#[cfg(test)]
#[path = "formal/tests.rs"]
mod tests;

#[cfg(doc)]
use super::Walk;
#[cfg(feature = "fuzzing")]
pub use fuzz::{Claim, check};
