//! Extracts production's Reed-Solomon encoding, checking and decoding and the claims about them
//! to Lean.
//!
//! Both are compiled unchanged from `coding`: `reed_solomon/rules.rs` is the code under proof and
//! `reed_solomon/formal.rs` (with `formal/`) states, in Rust, the claims that Lean proves. The
//! modules mirror `coding::reed_solomon`, so `formal.rs` reaches the code as `super::rules` in
//! both crates. See the README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

#[path = "../../../coding/src/reed_solomon/rules.rs"]
mod rules;

#[path = "../../../coding/src/reed_solomon/formal.rs"]
mod formal;
