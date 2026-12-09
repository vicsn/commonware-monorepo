//! What the claims run on: the [`model`] of production's `Backend`, which holds the
//! assumptions, and the [`harness`] that runs production's rules for the claims.

#[path = "environment/harness.rs"]
pub(crate) mod harness;
#[path = "environment/model.rs"]
pub(crate) mod model;
