//! The threat model, one module per role:
//!
//! - [`terms`]: the values of a handshake as terms. These are the cryptographic assumptions.
//! - [`instance`]: the honest peers' side, the symbolic instance of production's traits that the
//!   steps run on.
//! - [`hashed`]: the same instance, except that peers compare transcripts and confirmations by
//!   their digests under any hash. The claims about single steps run on it.
//! - [`attacker`]: what the attacker computes from the terms it knows.
//! - [`trace`]: runs of production's steps, in which the attacker chooses every action and learns
//!   every message, and the trace that a run records.
//!
//! The claims in [`super::claims`] are stated over all of them, so an auditor reads all of them.

#[path = "model/attacker.rs"]
pub(crate) mod attacker;
#[path = "model/hashed.rs"]
pub(crate) mod hashed;
#[path = "model/instance.rs"]
pub(crate) mod instance;
#[path = "model/trace.rs"]
pub(crate) mod trace;
#[path = "model/terms.rs"]
pub(crate) mod terms;
