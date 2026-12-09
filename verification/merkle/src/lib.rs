//! Extracts production's single-element verification and its formal statements to Lean.
//!
//! Both are compiled unchanged from `storage`: `proof/{element,range,multi}.rs` are the code under
//! proof and `formal.rs` (with `formal/`) states, in Rust, the claims that Lean proves. The modules mirror `storage::merkle`, so the files' relative paths resolve the same
//! way in both crates. See the README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

#[path = "../../../storage/src/merkle/proof/element.rs"]
mod element;

#[path = "../../../storage/src/merkle/proof/multi.rs"]
mod multi;

#[path = "../../../storage/src/merkle/proof/range.rs"]
mod range;

mod proof {
    pub(crate) use super::{element, multi, range};
}

#[path = "../../../storage/src/merkle/formal.rs"]
mod formal;

#[path = "../../../storage/src/qmdb/operation/frame.rs"]
mod frame;

/// Mirrors `storage::merkle`, so that `crate::merkle::{proof, formal}` resolve in both crates.
mod merkle {
    pub(crate) use crate::{formal, proof};
}

/// Mirrors `storage::qmdb`, so that `crate::qmdb::operation::frame` resolves in both crates.
mod qmdb {
    pub(crate) mod operation {
        pub(crate) use crate::frame;
    }
}

#[path = "../../../storage/src/qmdb/formal.rs"]
mod qmdb_formal;
