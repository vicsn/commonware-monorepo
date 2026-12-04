//! Runs the claims of [`super`] on production's structures, for the `proofs_malleability`
//! fuzz target. This glue is not extracted or proved.

use crate::merkle::{
    Family, Location, Position,
    hasher::Hasher,
    proof::{
        FamilyNodes, Proof,
        element::Nodes,
        multi::{Multi, multi_root},
        range::range_root,
    },
};
use alloc::vec::Vec;

/// Run the formally verified claims about range verification, a single element included, on the
/// structure of family `F` whose leaf at each location `i` holds `elements[i]` and whose root
/// under `hasher` and the proofs' inactive peaks is `root`, and compare production's
/// `verify_range_inclusion` with the `range_root` that Lean proves the claims about.
///
/// `honest` is the structure's proof of the `count` elements from location `start`, and
/// `other_elements` from `other_start` with `other` is the adversary's proof. Checks that:
///
/// - production accepts `honest`, and accepts each proof exactly when `range_root` gives `root`
///   for it, compared by bytes;
/// - `super::claims::range_binding` holds at every location both ranges hold;
/// - `super::claims::single_range` and `super::claims::in_range` hold for each proof of one
///   element;
/// - when `honest` proves one element, `super::claims::completeness` holds for it on the peak
///   that `F::peaks` says holds it, and when `other` proves one element at the same location,
///   `super::claims::root_binding`, `super::claims::size_binding` and `super::claims::binding`
///   (on that peak) hold for the two proofs.
///
/// Lean proves every claim true. Returns whether production accepts `other`, or `None` if a
/// check fails: with SHA-256, a failed binding claim would show a hash collision, and a failed
/// comparison a divergence between the proved reconstruction and the rest of the verifier.
///
/// # Panics
///
/// Panics if `count` is zero, if the range is not within `elements`, or if the peaks of `F` do
/// not tile the leaves.
#[allow(clippy::too_many_arguments)]
pub fn check_range_claims<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
    root: &H::Digest,
    start: u64,
    count: u64,
    honest: &Proof<F, H::Digest>,
    other_start: u64,
    other_elements: &[Vec<u8>],
    other: &Proof<F, H::Digest>,
) -> Option<bool> {
    let leaves = elements.len() as u64;
    assert!(
        count > 0 && start < leaves && count <= leaves - start,
        "{count} elements from {start} are not leaves of {leaves}"
    );
    let honest_elements = &elements[start as usize..(start + count) as usize];
    let nodes = FamilyNodes::<F, H>::new(hasher);

    // Production's verdict, which must be whether the proved reconstruction gives `root`.
    let verdict = |proof: &Proof<F, H::Digest>, start: u64, elements: &[Vec<u8>]| {
        let accepted = proof.verify_range_inclusion(hasher, Location::new(start), elements, root);
        let mut unused = Vec::new();
        let reconstructed = range_root(
            &nodes,
            *proof.leaves,
            proof.inactive_peaks,
            start,
            elements.len() as u64,
            elements,
            &proof.digests,
            false,
            &mut unused,
        );
        (accepted == reconstructed.is_ok_and(|r| super::claims::terms::same(&r, root)))
            .then_some(accepted)
    };
    if verdict(honest, start, honest_elements) != Some(true) {
        return None;
    }
    let accepted = verdict(other, other_start, other_elements)?;

    // Range binding at every location both ranges hold.
    let other_end = other_start.saturating_add(other_elements.len() as u64);
    for location in start.max(other_start)..(start + count).min(other_end) {
        if !super::claims::range_binding(
            &nodes,
            location,
            *honest.leaves,
            honest.inactive_peaks,
            start,
            honest_elements,
            &honest.digests,
            *other.leaves,
            other.inactive_peaks,
            other_start,
            other_elements,
            &other.digests,
        ) {
            return None;
        }
    }

    // The claims about single-element verification, for each proof of one element.
    let single = |proof: &Proof<F, H::Digest>, location: u64, elements: &[Vec<u8>]| {
        elements.len() != 1
            || (super::claims::single_range(
                &nodes,
                *proof.leaves,
                proof.inactive_peaks,
                location,
                elements,
                &proof.digests,
            ) && super::claims::in_range(
                &nodes,
                *proof.leaves,
                proof.inactive_peaks,
                location,
                &elements[0],
                &proof.digests,
            ))
    };
    if !single(honest, start, honest_elements) || !single(other, other_start, other_elements) {
        return None;
    }
    if count != 1 {
        return Some(accepted);
    }
    let location = start;
    let stored = &elements[location as usize];
    let size = Position::<F>::try_from(Location::<F>::new(leaves)).expect("invalid leaf count");
    let mut first = 0u64;
    for (position, height) in F::peaks(size) {
        let width = 1u64 << height;
        if location < first + width {
            if !super::claims::completeness(
                &nodes,
                *position,
                height,
                first,
                elements,
                location - first,
            ) {
                return None;
            }
            if other_start != location || other_elements.len() != 1 {
                return Some(accepted);
            }
            let element = &other_elements[0];
            let mut path = Vec::new();
            super::model::siblings(
                &nodes,
                *position,
                height,
                elements,
                first,
                location - first,
                &mut path,
            );
            let holds = super::claims::size_binding(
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
            ) && super::claims::binding(
                &nodes,
                *position,
                height,
                first,
                location,
                stored,
                &path,
                element,
                &other.digests,
            );
            return holds.then_some(accepted);
        }
        first += width;
    }
    panic!("the peaks of {leaves} leaves end at {first}");
}

/// Run the formally verified multi-proof binding claim on two multi-proofs of the structure of
/// family `F`: `honest` of `honest_elements` at `honest_locations`, and `other` of
/// `other_elements` at `other_locations`, at `location`, which both must select. The digest
/// positions are those [`super::super::multi_proof_positions`] gives each proof, or none if it
/// rejects the locations. Returns `false` if the claim fails, which with SHA-256 would show a
/// hash collision.
#[allow(clippy::too_many_arguments)]
pub fn check_multi_claims<F: Family, H: Hasher<F>>(
    hasher: &H,
    location: u64,
    honest_locations: &[u64],
    honest_elements: &[Vec<u8>],
    honest: &Proof<F, H::Digest>,
    other_locations: &[u64],
    other_elements: &[Vec<u8>],
    other: &Proof<F, H::Digest>,
) -> bool {
    let positions = |proof: &Proof<F, H::Digest>, locations: &[u64]| -> Vec<u64> {
        let locations: Vec<Location<F>> = locations.iter().map(|l| Location::new(*l)).collect();
        super::super::multi_proof_positions(proof.leaves, &locations)
            .map(|positions| positions.iter().map(|p| **p).collect())
            .unwrap_or_default()
    };
    let nodes = FamilyNodes::<F, H>::new(hasher);
    super::claims::multi_binding(
        &nodes,
        location,
        *honest.leaves,
        honest.inactive_peaks,
        honest_locations,
        honest_elements,
        &positions(honest, honest_locations),
        &honest.digests,
        *other.leaves,
        other.inactive_peaks,
        other_locations,
        other_elements,
        &positions(other, other_locations),
        &other.digests,
    )
}

/// Run the formally verified multi-proof strictness claim on a multi-proof of the structure of
/// family `F`, and compare production's `verify_multi_inclusion` with the `multi_root` that Lean
/// proves the claims about: it accepts `elements` at `locations` with `proof` under `root` exactly
/// when `multi_root` gives `root` over the digest positions that
/// [`super::super::multi_proof_positions`] reads for `locations`. `locations` and `elements` are
/// the adversary's, so they may repeat, descend or differ in length; the proof's digests are not
/// checked against the positions here. Returns `false` if the claim fails or the two disagree.
pub fn check_multi_verifier<F: Family, H: Hasher<F>>(
    hasher: &H,
    locations: &[u64],
    elements: &[Vec<u8>],
    proof: &Proof<F, H::Digest>,
    root: &H::Digest,
) -> bool {
    let typed: Vec<Location<F>> = locations.iter().map(|l| Location::new(*l)).collect();
    let positions: Option<Vec<u64>> = super::super::multi_proof_positions(proof.leaves, &typed)
        .ok()
        .map(|positions| positions.iter().map(|p| **p).collect());
    let nodes = FamilyNodes::<F, H>::new(hasher);
    if !super::claims::multi_rejects(
        &nodes,
        *proof.leaves,
        proof.inactive_peaks,
        locations,
        elements,
        positions.as_deref().unwrap_or(&[]),
        &proof.digests,
    ) {
        return false;
    }
    // Production reads the elements as a list of pairs, so it needs one for each location.
    if locations.len() != elements.len() || locations.is_empty() {
        return true;
    }
    let pairs: Vec<(Location<F>, &Vec<u8>)> = typed.iter().copied().zip(elements).collect();
    let accepted = proof.verify_multi_inclusion(hasher, &pairs, root);
    let expected = positions.is_some_and(|positions| {
        positions.len() == proof.digests.len()
            && multi_root(
                &nodes,
                *proof.leaves,
                proof.inactive_peaks,
                &Multi {
                    locations,
                    elements,
                    positions: &positions,
                    digests: &proof.digests,
                },
            )
            .is_some_and(|reconstructed| reconstructed == *root)
    });
    accepted == expected
}

/// Whether [`check_multi_completeness`] says something about the structure of family `F` whose
/// leaf at each location `i` holds `elements[i]`: its peaks tile the leaves and its nodes, sorted
/// by position, have distinct positions. The claim returns `true` without a check
/// otherwise, so the fuzzer asserts this to keep it from passing vacuously.
pub fn multi_completeness_applies<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
) -> bool {
    let nodes = FamilyNodes::<F, H>::new(hasher);
    let leaves = elements.len() as u64;
    let Some(peaks) = nodes.peaks(leaves) else {
        return false;
    };
    if peaks.len() > 64 || !crate::merkle::proof::range::valid_peaks(&peaks, 0, 0, leaves) {
        return false;
    }
    let (mut positions, mut digests, mut list) = (Vec::new(), Vec::new(), Vec::new());
    super::model::peak_nodes(
        &nodes,
        &peaks,
        0,
        elements,
        &mut positions,
        &mut digests,
        &mut list,
    );
    let (mut sorted_positions, mut sorted_digests) = (Vec::new(), Vec::new());
    super::model::sort_nodes(
        &positions,
        &digests,
        0,
        &mut sorted_positions,
        &mut sorted_digests,
    );
    !super::claims::terms::descends(&sorted_positions, 0)
}

/// Run the formally verified multi-proof completeness claim on the structure of family `F` whose
/// leaf at each location `i` holds `elements[i]`, with no inactive peaks, for the strictly
/// ascending `locations`: the proof that lists every node is accepted with the honest root.
/// Returns `false` if the claim fails. Lean proves it true; a `false` would mean the
/// extracted `multi.rs` is not the code that runs.
pub fn check_multi_completeness<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
    locations: &[u64],
) -> bool {
    let chosen: Vec<&Vec<u8>> = locations
        .iter()
        .filter_map(|l| elements.get(*l as usize))
        .collect();
    let nodes = FamilyNodes::<F, H>::new(hasher);
    super::claims::multi_completeness(&nodes, 0, elements, locations, &chosen)
}

#[cfg(test)]
mod tests {
    use super::{check_multi_completeness, multi_completeness_applies};
    use crate::merkle::{Bagging::ForwardFold, Family, hasher::Standard, mmb, mmr};
    use commonware_cryptography::Sha256;

    fn check<F: Family>() {
        let hasher = Standard::<Sha256>::new(ForwardFold);
        for leaves in 1..70u8 {
            let elements: Vec<Vec<u8>> = (0..leaves).map(|i| vec![i, i ^ 0x5a]).collect();
            assert!(multi_completeness_applies::<F, _>(&hasher, &elements));
            let n = u64::from(leaves);
            for locations in [vec![0], vec![n - 1], vec![0, n - 1], (0..n).collect()] {
                assert!(check_multi_completeness::<F, _>(
                    &hasher, &elements, &locations
                ));
            }
        }
    }

    #[test]
    fn multi_completeness_applies_to_mmr() {
        check::<mmr::Family>();
    }

    #[test]
    fn multi_completeness_applies_to_mmb() {
        check::<mmb::Family>();
    }
}
