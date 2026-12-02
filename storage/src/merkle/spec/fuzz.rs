//! Runs the claims of [`super`] on production's structures, for the `proofs_malleability`
//! fuzz target. This glue is not extracted or proved.

use crate::merkle::{
    Family, Location, Position,
    hasher::Hasher,
    proof::{FamilyNodes, Proof},
};
use alloc::{format, vec::Vec};

/// Run the formally verified claims about single-element verification on the structure of
/// family `F` whose leaf at each location `i` holds `elements[i]`.
///
/// `honest` is the structure's proof of `location`, and `element` with `other` is an
/// adversarial proof at the same location. Finds the peak that holds `location` with `F::peaks`
/// and runs `super::claims::root_binding` on the two proofs and `super::claims::completeness` and
/// `super::claims::binding` on that peak, which Lean proves true. Also checks that the single-element
/// path through `element.rs` returns what the general range reconstruction returns for both
/// proofs, result or error, which ties the proved code to the rest of the verifier. Returns
/// `false` if either check fails.
///
/// # Panics
///
/// Panics if `location` is not a leaf or if the peaks of `F` do not tile the leaves.
pub fn check_element_claims<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
    location: u64,
    honest: &Proof<F, H::Digest>,
    element: &[u8],
    other: &Proof<F, H::Digest>,
) -> bool {
    let leaves = elements.len() as u64;
    assert!(
        location < leaves,
        "location {location} is not a leaf of {leaves}"
    );
    let loc = Location::<F>::new(location);
    let stored = &elements[location as usize];
    let same_as_range = |proof: &Proof<F, H::Digest>, element: &[u8]| {
        let single = proof.reconstruct_root(hasher, loc, [element]);
        let mut collected = Vec::new();
        let range = proof.reconstruct_root_inner(hasher, loc, [element], Some(&mut collected));
        format!("{single:?}") == format!("{range:?}")
    };
    if !same_as_range(honest, stored) || !same_as_range(other, element) {
        return false;
    }
    let size = Position::<F>::try_from(Location::<F>::new(leaves)).expect("invalid leaf count");
    let mut start = 0u64;
    for (position, height) in F::peaks(size) {
        let width = 1u64 << height;
        if location < start + width {
            let nodes = FamilyNodes::<F, H>::new(hasher);
            let mut path = Vec::new();
            super::siblings(
                &nodes,
                *position,
                height,
                elements,
                start,
                location - start,
                &mut path,
            );
            return super::claims::in_range(
                &nodes,
                *other.leaves,
                other.inactive_peaks,
                location,
                element,
                &other.digests,
            ) && super::claims::size_binding(
                &nodes,
                location,
                stored,
                *honest.leaves,
                honest.inactive_peaks,
                &honest.digests,
                element,
                *other.leaves,
                other.inactive_peaks,
                &other.digests,
            ) && super::claims::root_binding(
                &nodes,
                location,
                stored,
                *honest.leaves,
                honest.inactive_peaks,
                &honest.digests,
                element,
                *other.leaves,
                other.inactive_peaks,
                &other.digests,
            ) && super::claims::completeness(
                &nodes,
                *position,
                height,
                start,
                elements,
                location - start,
            ) && super::claims::binding(
                &nodes,
                *position,
                height,
                start,
                location,
                stored,
                &path,
                element,
                &other.digests,
            );
        }
        start += width;
    }
    panic!("the peaks of {leaves} leaves end at {start}");
}
