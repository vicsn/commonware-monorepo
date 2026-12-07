//! Extracts production's GF(2^16) arithmetic and the claims about it to Lean.
//!
//! Both are compiled unchanged from `cryptography`: `reed_solomon/engine/field.rs` is the code
//! under proof and `reed_solomon/formal.rs` (with `formal/`) states, in Rust, the claims that
//! Lean proves. The modules mirror `cryptography::reed_solomon`, so `formal.rs` reaches the
//! arithmetic as `super::engine::field` in both crates. See the README for what an auditor
//! reads.

#![allow(dead_code)]

mod engine;

#[path = "../../../cryptography/src/reed_solomon/formal.rs"]
mod formal;
