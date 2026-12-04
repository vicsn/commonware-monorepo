//! What production's floor walk guarantees, stated in Rust and proved in Lean.
//!
//! Each function of [`claims`] states what one method of [`Walk`] (`walk.rs`) guarantees when it
//! is called on any walk state, as a driver may call it. `verification/qmdb` compiles this module
//! and `walk.rs` unchanged, extracts them to Lean with Aeneas and proves that every function of
//! [`claims`] returns `true` on every input. An auditor reads only Rust: this file, [`claims`] and
//! `walk.rs`.
//!
//! Together the claims give the floor invariant: the floor a walk reaches lies in `floor..=tip`
//! and at or below every active update it did not decide. That holds for every driver that calls
//! the methods as follows, which the drivers in `any`'s batch and in `store` do but which is not
//! proved:
//!
//! - It starts the walk with [`Walk::new`] from a floor at or below every active update.
//! - It calls [`Walk::reach`] with the active updates in ascending order, each at or above the
//!   floor and below `end`, skipping none, and stops once `reach` returns `false`.
//! - It calls [`Walk::decide`] only right after `reach` returned `true`, while entries remain.
//! - It calls [`Walk::exhaust`] only when no active update remains in `floor..end`.
//!
//! Under these rules [`claims::reach_stops_at`] keeps the floor at or below the update just
//! reached, and so below every later one; [`claims::decide_passes_one`] moves it just past the
//! decided update, at or below the next; [`claims::exhaust_within`] keeps it at or below `end`,
//! and so below every remaining update.

#[path = "formal/claims.rs"]
pub(crate) mod claims;

use super::Walk;
