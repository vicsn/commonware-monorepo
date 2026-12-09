//! The inputs of the claims of [`super`]: one struct per claim, named for it, holding everything
//! the claim quantifies over except the `Nodes` it runs on, and [`Parts`], an operation given by
//! the encodings of its parts. What the adversary sends is in [`attacker`].
//!
//! [`attacker`]: super::super::attacker

use super::super::attacker::{CommitProof, OperationProof};
use alloc::vec::Vec;

/// A keyless operation, given by its variant and the encodings of its parts, as
/// [`variable`](super::super::environment::harness::variable) takes them. An append carries
/// `value`. A commit carries `value` as its metadata if `present`, and the floor encoded as
/// `floor`. The parts a variant does not carry are ignored.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Parts {
    /// Whether the operation is an append; otherwise it is a commit.
    pub append: bool,
    /// The encoding of the appended value, or of the commit's metadata.
    pub value: Vec<u8>,
    /// Whether a commit carries metadata.
    pub present: bool,
    /// The encoding of a commit's floor.
    pub floor: Vec<u8>,
}

/// The input of [`super::variable_injective`]: two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct VariableInjective {
    /// The first operation.
    pub a: Parts,
    /// The second operation.
    pub b: Parts,
}

/// The input of [`super::fixed_injective`]: the size of fixed values, and two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FixedInjective {
    /// The size of every encoded value.
    pub value_size: usize,
    /// The first operation.
    pub a: Parts,
    /// The second operation.
    pub b: Parts,
}

/// The input of [`super::value_binding`]: two proofs of operations at one location.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ValueBinding<D> {
    /// The location both proofs claim.
    pub location: u64,
    /// The first proof.
    pub a: OperationProof<D>,
    /// The second proof.
    pub b: OperationProof<D>,
}

/// The input of [`super::commit_binding`]: two proofs of a last commit.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CommitBinding<D> {
    /// The first proof.
    pub a: CommitProof<D>,
    /// The second proof.
    pub b: CommitProof<D>,
}
