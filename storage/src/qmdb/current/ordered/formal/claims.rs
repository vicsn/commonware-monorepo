//! The claims about exclusion proofs. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.

use super::harness::{Bytes, excluded_by, excluding};
use terms::{active, linked};

/// **An accepted exclusion proves that the key is not active.** (Safety.) In a database whose
/// active updates are linked, an active update that production's `excludes` accepts for `query`
/// proves `query` is not active. `ExclusionProof::verify` accepts on `excludes`, so this rules out
/// a server denying that an active key exists. Every honest database is linked, and an `excludes`
/// that omitted the `query == key` check, included `next` in the span or treated every span as
/// wrapping would accept an active key.
pub(crate) fn exclusion_sound(keys: &[Bytes], nexts: &[Bytes], i: usize, query: &Bytes) -> bool {
    if i >= keys.len() || !linked(keys, nexts) || !excluded_by(keys, nexts, i, query) {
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
pub(crate) fn exclusion_complete(keys: &[Bytes], nexts: &[Bytes], query: &Bytes) -> bool {
    if keys.len() == 0 || !linked(keys, nexts) || active(keys, query) {
        return true;
    }
    excluding(keys, nexts, query) == 1
}

/// The terms the claims are stated in. Lean checks every function of [`super`] as a claim, so
/// these live in a module of their own.
pub(crate) mod terms {
    use super::super::{
        super::successor::next_index,
        harness::{Bytes, bytes_eq, bytes_lt},
    };

    /// Whether `key` is one of the active keys `keys`.
    pub(crate) fn active(keys: &[Bytes], key: &Bytes) -> bool {
        let mut i = 0;
        while i < keys.len() {
            if bytes_eq(&keys[i].0, &key.0) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether `keys` is strictly ascending, so its keys are distinct.
    pub(crate) fn ascending(keys: &[Bytes]) -> bool {
        let mut i = 1;
        while i < keys.len() {
            if !bytes_lt(&keys[i - 1].0, &keys[i].0) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether the active updates, the key `keys[i]` with next key `nexts[i]`, are linked as
    /// link repair (`any::batch::repair_links`) links them: the keys are strictly ascending and
    /// every next key is the key that production's `next_index` picks after the update's own,
    /// so the next keys form one cyclic, sorted list over exactly the active keys.
    pub(crate) fn linked(keys: &[Bytes], nexts: &[Bytes]) -> bool {
        if nexts.len() != keys.len() || !ascending(keys) {
            return false;
        }
        let mut i = 0;
        while i < keys.len() {
            if !bytes_eq(&keys[next_index(&keys[i], keys)].0, &nexts[i].0) {
                return false;
            }
            i += 1;
        }
        true
    }
}
