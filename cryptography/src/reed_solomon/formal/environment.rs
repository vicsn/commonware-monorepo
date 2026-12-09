//! What the claims run on:
//!
//! - [`model`]: what production does not compute. In [`model::reference`] the textbook
//!   definitions the claims compare production with, and in [`model::elements`] and
//!   [`model::rate`] the shards of one field element each on which the claims run production's
//!   schedules.
//! - [`harness`]: plumbing that builds production's tables for the claims. It adds no assumption.

#[path = "environment/harness.rs"]
pub(crate) mod harness;
#[path = "environment/model.rs"]
pub(crate) mod model;
