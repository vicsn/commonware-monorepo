//! The inputs of the claims of [`super`]: one struct per claim, named for it, holding everything
//! the claim quantifies over except the `Nodes` it runs on, and [`Operation`], an operation given
//! by the encodings of its parts. What the adversary sends is in [`attacker`].
//!
//! [`attacker`]: super::super::attacker

use super::super::attacker::{LocatedProof, OperationProof};
use crate::qmdb::operation::frame::Keyless;
use alloc::vec::Vec;

/// A keyless operation, production's [`Keyless`] over the encodings of its parts: an append of a
/// value, or a commit with optional metadata and a floor.
pub type Operation = Keyless<Vec<u8>, Vec<u8>>;

/// The input of [`super::variable_injective`]: two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct VariableInjective {
    /// The first operation.
    pub a: Operation,
    /// The second operation.
    pub b: Operation,
}

/// The input of [`super::fixed_injective`]: the size of fixed values, and two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FixedInjective {
    /// The size of every encoded value.
    pub value_size: usize,
    /// The first operation.
    pub a: Operation,
    /// The second operation.
    pub b: Operation,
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
    pub a: LocatedProof<D>,
    /// The second proof.
    pub b: LocatedProof<D>,
}
