//! Extracts production's single-element verification and its formal statements to Lean.
//!
//! Both are compiled unchanged from `storage`: `proof/element.rs` is the code under proof and
//! `spec.rs` (with `spec/extract.rs`) states, in Rust, the assumption and the claims that Lean
//! proves. The modules mirror `storage::merkle`, so the files' relative paths resolve the same
//! way in both crates. See the README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

#[path = "../../../storage/src/merkle/proof/element.rs"]
mod element;

mod proof {
    pub(crate) use super::element;
}

#[path = "../../../storage/src/merkle/spec.rs"]
mod spec;
