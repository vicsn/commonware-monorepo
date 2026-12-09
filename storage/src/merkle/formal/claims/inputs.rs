//! The inputs of the claims of [`super`]: one struct per claim, named for it, holding everything
//! the claim quantifies over except the [`Nodes`] it runs on. What the adversary sends is in
//! [`attacker`]; what is trusted is named here.
//!
//! [`Nodes`]: super::super::super::proof::element::Nodes
//! [`attacker`]: super::super::attacker

use super::super::{
    attacker::{MultiProof, Opening, PeakOpening, RangeProof},
    environment::model::Peak,
};
use alloc::vec::Vec;

/// The input of [`super::completeness`]: the structure whose leaf at each location `i` holds
/// `elements[i]`, one of its peaks, and the index of the leaf of that peak to open.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Completeness {
    /// The peak, trusted to have the shape it states.
    pub peak: Peak,
    /// The leaves of the structure, indexed by location.
    pub elements: Vec<Vec<u8>>,
    /// The index of the opened leaf among the peak's leaves.
    pub index: u64,
}

/// The input of [`super::binding`]: two openings of the leaf at one location of one peak.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Binding<D> {
    /// The peak, trusted to have the shape it states.
    pub peak: Peak,
    /// The location both openings claim.
    pub location: u64,
    /// The first opening.
    pub a: PeakOpening<D>,
    /// The second opening.
    pub b: PeakOpening<D>,
}

/// The input of [`super::root_binding`]: two single-element proofs of one location.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct RootBinding<D> {
    /// The location both proofs claim.
    pub location: u64,
    /// The first proof.
    pub a: Opening<D>,
    /// The second proof.
    pub b: Opening<D>,
}

/// The input of [`super::single_range`]: a range proof, which the claim reads when it proves one
/// element.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SingleRange<D, E> {
    /// The proof.
    pub proof: RangeProof<D, E>,
}

/// The input of [`super::range_binding`]: two range proofs and a location both may hold.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct RangeBinding<D, E> {
    /// The location compared.
    pub location: u64,
    /// The first proof.
    pub a: RangeProof<D, E>,
    /// The second proof.
    pub b: RangeProof<D, E>,
}

/// The input of [`super::multi_binding`]: two multi-proofs, a location both may select, and the
/// index at which each lists it.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MultiBinding<D, E> {
    /// The location compared.
    pub location: u64,
    /// The first proof.
    pub a: MultiProof<D, E>,
    /// The index of `location` among the locations of `a`.
    pub index_a: usize,
    /// The second proof.
    pub b: MultiProof<D, E>,
    /// The index of `location` among the locations of `b`.
    pub index_b: usize,
}

/// The input of [`super::multi_completeness`]: the structure whose leaf at each location `i` holds
/// `elements[i]`, its number of inactive peaks, and the locations a multi-proof selects with the
/// elements it gives for them.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MultiCompleteness<E> {
    /// The number of inactive peaks of the honest root.
    pub inactive: usize,
    /// The leaves of the structure, indexed by location.
    pub elements: Vec<Vec<u8>>,
    /// The selected locations.
    pub locations: Vec<u64>,
    /// The elements given for the selected locations.
    pub chosen: Vec<E>,
}
