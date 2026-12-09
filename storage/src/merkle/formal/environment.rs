//! What the claims of [`super::claims`] run on: the honest structure they compare production
//! with ([`model`]), the plumbing that runs production's code for them ([`harness`]), and the
//! searches that find the collisions they report ([`extract`]).

#[path = "environment/extract.rs"]
pub(crate) mod extract;
#[path = "environment/harness.rs"]
pub(crate) mod harness;
#[path = "environment/model.rs"]
pub(crate) mod model;
