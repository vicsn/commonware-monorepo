//! Extracts production's SAKE steps and the claims about them to Lean.
//!
//! Both are compiled unchanged from `cryptography`: `handshake/sake/rules.rs` is the code under
//! proof and `handshake/sake/formal.rs` (with `formal/`) states, in Rust, the claims that Lean
//! proves. The modules mirror `cryptography::handshake::sake`, so `formal.rs` reaches the steps as
//! `super::rules` in both crates. See the README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

#[path = "../../../cryptography/src/handshake/sake/rules.rs"]
mod rules;

#[path = "../../../cryptography/src/handshake/sake/formal.rs"]
mod formal;
