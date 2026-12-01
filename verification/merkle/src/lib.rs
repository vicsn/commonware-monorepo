//! Extracts production's single-element verification and its formal statements to Lean.
//!
//! Both files are compiled unchanged from `storage`: `element.rs` is the code under proof and
//! `element_spec.rs` states, in Rust, the assumptions and claims that Lean proves. See the
//! README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

#[path = "../../../storage/src/merkle/proof/element.rs"]
mod element;

#[path = "../../../storage/src/merkle/proof/element_spec.rs"]
mod element_spec;
