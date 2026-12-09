//! Extracts production's floor walk, index chain, exclusion check and cyclic successor, and the
//! claims about them, to Lean.
//!
//! All are compiled unchanged from `storage`: `floor/walk.rs`, `index/chain.rs`,
//! `ordered/exclusion.rs` and `ordered/successor.rs` are the code under proof, and each
//! `formal.rs` (with `formal/`) states, in Rust, the claims that Lean proves. The modules mirror
//! `storage`, so `floor/formal.rs` reaches the walk as `super::Walk`, as it does in
//! `storage::qmdb::floor`. See the README for what an auditor reads.

#![allow(dead_code)]

#[path = "../../../storage/src/qmdb/floor/walk.rs"]
mod walk;

pub(crate) use walk::Walk;

#[path = "../../../storage/src/qmdb/floor/formal.rs"]
mod formal;

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

#[path = "../../../storage/src/index/chain.rs"]
mod chain;

#[path = "../../../storage/src/index/formal.rs"]
mod index_formal;

/// Mirrors `storage::qmdb::current::ordered`, so its `formal.rs` reaches `exclusion.rs` and
/// `successor.rs` as `super::exclusion` and `super::successor`.
#[path = "../../../storage/src/qmdb/current/ordered"]
mod ordered {
    pub(crate) mod exclusion;
    mod formal;
    pub(crate) mod successor;
}
