//! What the claims of [`super::claims`] run on: the honest structure they compare production
//! with ([`model`]) and the searches that find the collisions they report ([`extract`]). The
//! claims call production's functions directly, so there is no harness.

#[path = "environment/extract.rs"]
pub(crate) mod extract;
#[path = "environment/model.rs"]
pub(crate) mod model;
