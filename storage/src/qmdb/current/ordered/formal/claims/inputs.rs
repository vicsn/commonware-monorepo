//! What the claims quantify over.

use super::super::environment::harness::Key;
use alloc::vec::Vec;

/// The active updates of an ordered database: the key `keys[i]` with next key `nexts[i]`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[cfg_attr(any(test, feature = "fuzzing"), derive(Debug))]
pub struct Ordered {
    /// The keys of the active updates.
    pub keys: Vec<Key>,
    /// The next key each active update carries.
    pub nexts: Vec<Key>,
}

/// A database `state`, the index `i` of an active update and a key `query` it may exclude.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[cfg_attr(any(test, feature = "fuzzing"), derive(Debug))]
pub struct ExclusionSound {
    /// The active updates.
    pub state: Ordered,
    /// The index of the update that excludes `query`.
    pub i: usize,
    /// The key the update excludes.
    pub query: Key,
}

/// A database `state` and a key `query` to prove absent.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[cfg_attr(any(test, feature = "fuzzing"), derive(Debug))]
pub struct ExclusionComplete {
    /// The active updates.
    pub state: Ordered,
    /// The key to prove absent.
    pub query: Key,
}
