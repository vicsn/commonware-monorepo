//! Extracts production's floor walk, index chain and exclusion check, and the claims about them,
//! to Lean.
//!
//! All are compiled unchanged from `storage`: `floor/walk.rs`, `index/chain.rs` and
//! `ordered/exclusion.rs` are the code under proof, and each `formal.rs` (with `formal/`) states,
//! in Rust, the claims that Lean proves. The modules mirror `storage`, so `floor/formal.rs`
//! reaches the walk as `super::Walk`, as it does in `storage::qmdb::floor`. See the README for what an auditor reads.

#![allow(dead_code)]

#[path = "../../../storage/src/qmdb/floor/walk.rs"]
mod walk;

pub(crate) use walk::Walk;

#[path = "../../../storage/src/qmdb/floor/formal.rs"]
mod formal;

extern crate alloc;

#[path = "../../../storage/src/index/chain.rs"]
mod chain;

#[path = "../../../storage/src/index/formal.rs"]
mod index_formal;

/// Mirrors `storage::qmdb::current::ordered`, so its `formal.rs` reaches `exclusion.rs` as
/// `super::exclusion`.
#[path = "../../../storage/src/qmdb/current/ordered"]
mod ordered {
    pub(crate) mod exclusion;
    mod formal;
}
