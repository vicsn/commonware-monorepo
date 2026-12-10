//! What the adversary controls in the claims of [`super::claims`]: the proofs of operations it
//! sends. Every field is the adversary's choice, so these types bound what the claims quantify over
//! and need review.

use super::claims::inputs::Operation;
use crate::merkle::formal::attacker::Proof;

/// A single-operation proof of a keyless operation, given by the encodings of its parts.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct OperationProof<D> {
    /// The operation.
    pub operation: Operation,
    /// The proof of the operation's encoding.
    pub proof: Proof<D>,
}

/// A single-operation proof of a keyless operation, given by the encodings of its parts, at a
/// location.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct LocatedProof<D> {
    /// The location of the operation.
    pub location: u64,
    /// The operation.
    pub operation: Operation,
    /// The proof of the operation's encoding.
    pub proof: Proof<D>,
}
