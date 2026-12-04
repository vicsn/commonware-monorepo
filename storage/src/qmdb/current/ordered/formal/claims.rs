//! The claims about exclusion proofs. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.

use super::{
    harness::{Bytes, excluded_by, excluding},
    model::{active, linked},
};

/// **Exclusion soundness.** In a database whose active updates are linked, an active update that
/// production's `excludes` accepts for `query` proves `query` is not active.
pub(crate) fn exclusion_sound(updates: &[(Bytes, Bytes)], i: usize, query: &Bytes) -> bool {
    if i >= updates.len() || !linked(updates) || !excluded_by(updates, i, query) {
        return true;
    }
    !active(updates, query)
}

/// **Exclusion completeness.** In a database whose active updates are linked and not empty, every
/// key that is not active is excluded by exactly one active update, so an honest prover can always
/// prove it absent and no two updates disagree on whose span holds it.
pub(crate) fn exclusion_complete(updates: &[(Bytes, Bytes)], query: &Bytes) -> bool {
    if updates.len() == 0 || !linked(updates) || active(updates, query) {
        return true;
    }
    excluding(updates, query) == 1
}
