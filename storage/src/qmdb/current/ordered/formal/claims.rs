//! The claims about exclusion proofs. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.
//!
//! Keys are `u64`; [`super`] argues why the claims carry over to production's keys.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::{super::exclusion::excludes, environment::harness::excluding};
use terms::{active, linked};

/// **An accepted exclusion proves that the key is not active.** (Safety.) In a database whose
/// active updates are linked, an active update that production's `excludes` accepts for `query`
/// proves `query` is not active. `ExclusionProof::verify` accepts on `excludes`, so this rules out
/// a server denying that an active key exists. Every honest database is linked, and an `excludes`
/// that omitted the `query == key` check, included `next` in the span or treated every span as
/// wrapping would accept an active key.
/// Depends 59% on trusted code (statement 59%, assumptions 0%, plumbing 0%) of 73 lines.
pub(crate) fn exclusion_sound(input: &inputs::ExclusionSound) -> bool {
    let keys: &[u64] = &input.state.keys;
    let nexts: &[u64] = &input.state.nexts;
    let i = input.i;
    let query = input.query;
    if i >= keys.len() || !linked(keys, nexts) || !excludes(&keys[i], &nexts[i], &query) {
        return true;
    }
    !active(keys, query)
}

/// **Exactly one active update excludes each key that is not active.** (Safety and liveness.) In a
/// database whose active updates are linked and not empty, every key that is not active is excluded
/// by exactly one active update, so an honest prover can always prove it absent and no two updates
/// disagree on whose span holds it. An `excludes` that ignored the span wrapping past the largest
/// key would leave keys below the smallest and above the largest without a proof, and one that
/// treated every span as wrapping would let several updates claim the same key.
/// Depends 64% on trusted code (statement 51%, assumptions 0%, plumbing 13%) of 83 lines.
pub(crate) fn exclusion_complete(input: &inputs::ExclusionComplete) -> bool {
    let keys: &[u64] = &input.state.keys;
    let nexts: &[u64] = &input.state.nexts;
    let query = input.query;
    if keys.len() == 0 || !linked(keys, nexts) || active(keys, query) {
        return true;
    }
    excluding(keys, nexts, query) == 1
}
