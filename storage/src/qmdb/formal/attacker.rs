//! What the adversary controls in the claims of [`super::claims`]: the proofs of operations it
//! sends. Every field is the adversary's choice, so these types bound what the claims quantify over
//! and need review.

use super::claims::inputs::Parts;
use crate::merkle::formal::attacker::Proof;
use alloc::vec::Vec;

/// A single-operation proof of a keyless operation, given by the encodings of its parts.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct OperationProof<D> {
    /// The operation.
    pub parts: Parts,
    /// The proof of the operation's encoding.
    pub proof: Proof<D>,
}

/// A single-operation proof of a commit, given by the encodings of its parts, at a location.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CommitProof<D> {
    /// The location of the commit.
    pub location: u64,
    /// The encoding of the commit's metadata, read only if `present`.
    pub metadata: Vec<u8>,
    /// Whether the commit carries metadata.
    pub present: bool,
    /// The encoding of the commit's floor.
    pub floor: Vec<u8>,
    /// The proof of the commit's encoding.
    pub proof: Proof<D>,
}
