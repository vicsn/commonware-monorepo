//! Runs the claims of `super` on production's structures, for the `proofs_malleability` fuzz
//! target. `Claim` and `check` run any claim on production's nodes; the builders turn
//! production's proofs and honest structures into the claims' inputs; `check_range_verifier` and
//! `check_multi_verifier` compare production's verifiers with the reconstructions the claims are
//! about. This glue is not extracted or proved.

use super::{
    attacker,
    claims::{self, inputs},
    environment::model,
};
use crate::merkle::{
    Family, Location, Position,
    hasher::Hasher,
    proof::{
        FamilyNodes, Proof,
        element::Nodes,
        multi::{Multi, multi_root},
        range::{Inputs, range_root, valid_peaks},
    },
};
use alloc::vec::Vec;
use commonware_cryptography::Digest;

/// A claim of `super::claims` with its input, for elements of bytes and digests `D`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Claim<D> {
    /// `claims::completeness`.
    Completeness(inputs::Completeness<Vec<u8>>),
    /// `claims::binding`.
    Binding(inputs::Binding<D>),
    /// `claims::root_binding`.
    RootBinding(inputs::RootBinding<D>),
    /// `claims::single_range`.
    SingleRange(inputs::SingleRange<D, Vec<u8>>),
    /// `claims::range_binding`.
    RangeBinding(inputs::RangeBinding<D, Vec<u8>>),
    /// `claims::multi_binding`.
    MultiBinding(inputs::MultiBinding<D, Vec<u8>>),
    /// `claims::multi_completeness`.
    MultiCompleteness(inputs::MultiCompleteness<Vec<u8>>),
}

/// Whether `claim` holds on production's nodes of family `F` under `hasher`. Lean proves every
/// claim true: with SHA-256, a binding claim that fails would show a hash collision, and a
/// completeness claim that fails would mean the extracted code is not the code that runs.
pub fn check<F: Family, H: Hasher<F>>(hasher: &H, claim: &Claim<H::Digest>) -> bool {
    let nodes = FamilyNodes::<F, H>::new(hasher);
    match claim {
        Claim::Completeness(input) => claims::completeness(&nodes, input),
        Claim::Binding(input) => claims::binding(&nodes, input),
        Claim::RootBinding(input) => claims::root_binding(&nodes, input),
        Claim::SingleRange(input) => claims::single_range(&nodes, input),
        Claim::RangeBinding(input) => claims::range_binding(&nodes, input),
        Claim::MultiBinding(input) => claims::multi_binding(&nodes, input),
        Claim::MultiCompleteness(input) => claims::multi_completeness(&nodes, input),
    }
}

impl<F: Family, D: Digest> From<&Proof<F, D>> for attacker::Proof<D> {
    fn from(proof: &Proof<F, D>) -> Self {
        Self {
            leaves: *proof.leaves,
            inactive: proof.inactive_peaks,
            digests: proof.digests.clone(),
        }
    }
}

/// `proof` of `elements` from location `start`, as the claims take a range proof.
pub fn range_proof<F: Family, D: Digest>(
    proof: &Proof<F, D>,
    start: u64,
    elements: &[Vec<u8>],
) -> attacker::RangeProof<D, Vec<u8>> {
    attacker::RangeProof {
        start,
        elements: elements.to_vec(),
        proof: proof.into(),
    }
}

/// `proof` of `element`, as the claims take a single-element proof.
pub fn opening<F: Family, D: Digest>(proof: &Proof<F, D>, element: &[u8]) -> attacker::Opening<D> {
    attacker::Opening {
        element: element.to_vec(),
        proof: proof.into(),
    }
}

/// The digest positions that `super::super::multi_proof_positions` reads for `locations` in a
/// proof of `leaves` leaves, or `None` if it rejects them.
fn positions<F: Family>(leaves: Location<F>, locations: &[u64]) -> Option<Vec<u64>> {
    let typed: Vec<Location<F>> = locations.iter().map(|l| Location::new(*l)).collect();
    super::super::multi_proof_positions(leaves, &typed)
        .ok()
        .map(|positions| positions.iter().map(|p| **p).collect())
}

/// `proof` of `elements` at `locations`, as the claims take a multi-proof: its digests sit at the
/// positions that `super::super::multi_proof_positions` gives for `locations`, or at none if it
/// rejects them.
pub fn multi_proof<F: Family, D: Digest>(
    proof: &Proof<F, D>,
    locations: &[u64],
    elements: &[Vec<u8>],
) -> attacker::MultiProof<D, Vec<u8>> {
    attacker::MultiProof {
        locations: locations.to_vec(),
        elements: elements.to_vec(),
        positions: positions(proof.leaves, locations).unwrap_or_default(),
        proof: proof.into(),
    }
}

/// The peak that `F::peaks` says holds `location` in a structure of `leaves` leaves.
///
/// # Panics
///
/// Panics if `leaves` is not a valid leaf count, or if the peaks of `F` end before `location`.
pub fn honest_peak<F: Family>(leaves: u64, location: u64) -> model::Peak {
    let size = Position::<F>::try_from(Location::<F>::new(leaves)).expect("invalid leaf count");
    let mut first = 0u64;
    for (position, height) in F::peaks(size) {
        let width = 1u64 << height;
        if location < first + width {
            return model::Peak {
                position: *position,
                height,
                start: first,
            };
        }
        first += width;
    }
    panic!("the peaks of {leaves} leaves end at {first}");
}

/// The honest opening of the leaf at `location` of `peak`, in the structure of family `F` whose
/// leaf at each location `i` holds `elements[i]`.
///
/// # Panics
///
/// Panics if the peak's leaves are not among `elements`.
pub fn honest_opening<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
    peak: &model::Peak,
    location: u64,
) -> attacker::PeakOpening<H::Digest> {
    let nodes = FamilyNodes::<F, H>::new(hasher);
    let all = Inputs {
        start: 0,
        end: elements.len() as u64,
        elements,
        siblings: &[],
    };
    let mut siblings = Vec::new();
    assert!(
        model::siblings(
            &nodes,
            peak.position,
            peak.height,
            peak.start,
            &all,
            location - peak.start,
            &mut siblings,
        ),
        "the peak's leaves are not among the elements"
    );
    attacker::PeakOpening {
        element: elements[location as usize].clone(),
        siblings,
    }
}

/// The claims about range verification, a single element included, on two range proofs of the
/// structure of family `F` whose leaf at each location `i` holds `elements[i]`: `honest`, the
/// structure's proof of the `count` elements from location `start`, and `other`, the adversary's
/// proof of `other_elements` from `other_start`. They are:
///
/// - `claims::range_binding` at every location both ranges hold;
/// - `claims::single_range` and `claims::root_binding` (of the proof with itself, at its
///   location) for each proof of one element;
/// - when `honest` proves one element, `claims::completeness` for it on the peak that
///   `honest_peak` gives, and when `other` proves one element at the same location,
///   `claims::root_binding` and `claims::binding` (on that peak, with the digests of `other`
///   as its path) for the two proofs.
///
/// # Panics
///
/// Panics if `count` is zero, if the range is not within `elements`, or if the peaks of `F` do
/// not tile the leaves.
#[allow(clippy::too_many_arguments)]
pub fn range_claims<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
    start: u64,
    count: u64,
    honest: &Proof<F, H::Digest>,
    other_start: u64,
    other_elements: &[Vec<u8>],
    other: &Proof<F, H::Digest>,
) -> Vec<Claim<H::Digest>> {
    let leaves = elements.len() as u64;
    assert!(
        count > 0 && start < leaves && count <= leaves - start,
        "{count} elements from {start} are not leaves of {leaves}"
    );
    let honest_elements = &elements[start as usize..(start + count) as usize];
    let mut claims = Vec::new();

    // Range binding at every location both ranges hold.
    let other_end = other_start.saturating_add(other_elements.len() as u64);
    for location in start.max(other_start)..(start + count).min(other_end) {
        claims.push(Claim::RangeBinding(inputs::RangeBinding {
            location,
            a: range_proof(honest, start, honest_elements),
            b: range_proof(other, other_start, other_elements),
        }));
    }

    // The claims about single-element verification, for each proof of one element.
    for (proof, location, elements) in [
        (honest, start, honest_elements),
        (other, other_start, other_elements),
    ] {
        if elements.len() == 1 {
            claims.push(Claim::SingleRange(inputs::SingleRange {
                proof: range_proof(proof, location, elements),
            }));
            claims.push(Claim::RootBinding(inputs::RootBinding {
                location,
                a: opening(proof, &elements[0]),
                b: opening(proof, &elements[0]),
            }));
        }
    }
    if count != 1 {
        return claims;
    }

    // Completeness on the peak that holds the location, and binding against the other proof.
    let location = start;
    claims.push(Claim::Completeness(inputs::Completeness {
        peak: honest_peak::<F>(leaves, location),
        elements: elements.to_vec(),
        index: location - honest_peak::<F>(leaves, location).start,
    }));
    if other_start != location || other_elements.len() != 1 {
        return claims;
    }
    let stored = &elements[location as usize];
    let element = &other_elements[0];
    claims.push(Claim::RootBinding(inputs::RootBinding {
        location,
        a: opening(honest, stored),
        b: opening(other, element),
    }));
    let peak = honest_peak::<F>(leaves, location);
    claims.push(Claim::Binding(inputs::Binding {
        a: honest_opening::<F, H>(hasher, elements, &peak, location),
        peak,
        location,
        b: attacker::PeakOpening {
            element: element.clone(),
            siblings: other.digests.clone(),
        },
    }));
    claims
}

/// Compare production's `verify_range_inclusion` with the `range_root` that Lean proves the
/// claims about: it accepts `elements` from location `start` with `proof` under `root` exactly
/// when `range_root` gives `root` for them, compared by bytes. Returns production's verdict, or
/// `None` if the two disagree.
pub fn check_range_verifier<F: Family, H: Hasher<F>>(
    hasher: &H,
    root: &H::Digest,
    proof: &Proof<F, H::Digest>,
    start: u64,
    elements: &[Vec<u8>],
) -> Option<bool> {
    let nodes = FamilyNodes::<F, H>::new(hasher);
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
    (accepted == reconstructed.is_ok_and(|r| crate::formal_hash::same(&r, root)))
        .then_some(accepted)
}

/// The multi-proof binding claim on two multi-proofs of the structure of family `F`, at
/// `location`: `honest` of `honest_elements` at `honest_locations`, and `other` of
/// `other_elements` at `other_locations`, as `multi_proof` reads them, each at the first index
/// that lists `location`. Returns `None` if a proof does not select `location`.
#[allow(clippy::too_many_arguments)]
pub fn multi_binding_claim<F: Family, D: Digest>(
    location: u64,
    honest_locations: &[u64],
    honest_elements: &[Vec<u8>],
    honest: &Proof<F, D>,
    other_locations: &[u64],
    other_elements: &[Vec<u8>],
    other: &Proof<F, D>,
) -> Option<Claim<D>> {
    let index = |locations: &[u64]| locations.iter().position(|l| *l == location);
    Some(Claim::MultiBinding(inputs::MultiBinding {
        location,
        index_a: index(honest_locations)?,
        a: multi_proof(honest, honest_locations, honest_elements),
        index_b: index(other_locations)?,
        b: multi_proof(other, other_locations, other_elements),
    }))
}

/// Compare production's `verify_multi_inclusion` with the `multi_root` that Lean proves the
/// claims about: it accepts `elements` at `locations` with `proof` under `root` exactly when
/// `multi_root` gives `root` over the digest positions that
/// `super::super::multi_proof_positions` reads for `locations`. `locations` and `elements` are
/// the adversary's, so they may repeat, descend or differ in length; the proof's digests are not
/// checked against the positions here. Returns `false` if the two disagree.
pub fn check_multi_verifier<F: Family, H: Hasher<F>>(
    hasher: &H,
    locations: &[u64],
    elements: &[Vec<u8>],
    proof: &Proof<F, H::Digest>,
    root: &H::Digest,
) -> bool {
    let positions = positions(proof.leaves, locations);
    let nodes = FamilyNodes::<F, H>::new(hasher);
    // Production reads the elements as a list of pairs, so it needs one for each location.
    if locations.len() != elements.len() || locations.is_empty() {
        return true;
    }
    let pairs: Vec<(Location<F>, &Vec<u8>)> = locations
        .iter()
        .map(|l| Location::new(*l))
        .zip(elements)
        .collect();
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

/// The multi-proof completeness claim on the structure whose leaf at each location `i` holds
/// `elements[i]`, with no inactive peaks, for `locations` and the elements there. The claim
/// runs on no digest of the input, so it fits a `Claim` of any digest type.
pub fn multi_completeness_claim<D>(elements: &[Vec<u8>], locations: &[u64]) -> Claim<D> {
    Claim::MultiCompleteness(inputs::MultiCompleteness {
        inactive: 0,
        elements: elements.to_vec(),
        locations: locations.to_vec(),
        chosen: locations
            .iter()
            .filter_map(|l| elements.get(*l as usize).cloned())
            .collect(),
    })
}

/// Whether `claims::multi_completeness` says something about the structure of family `F` whose
/// leaf at each location `i` holds `elements[i]`: its peaks tile the leaves and its nodes, sorted
/// by position, have distinct positions. The claim returns `true` without a check otherwise, so
/// the fuzzer asserts this to keep it from passing vacuously.
pub fn multi_completeness_applies<F: Family, H: Hasher<F>>(
    hasher: &H,
    elements: &[Vec<u8>],
) -> bool {
    let nodes = FamilyNodes::<F, H>::new(hasher);
    let leaves = elements.len() as u64;
    let Some(peaks) = nodes.peaks(leaves) else {
        return false;
    };
    if peaks.len() > 64 || !valid_peaks(&peaks, 0, 0, leaves) {
        return false;
    }
    let (mut positions, mut digests, mut list) = (Vec::new(), Vec::new(), Vec::new());
    model::peak_nodes(
        &nodes,
        &peaks,
        0,
        elements,
        &mut positions,
        &mut digests,
        &mut list,
    );
    let (mut sorted_positions, mut sorted_digests) = (Vec::new(), Vec::new());
    model::sort_nodes(
        &positions,
        &digests,
        0,
        &mut sorted_positions,
        &mut sorted_digests,
    );
    !claims::terms::descends(&sorted_positions, 0)
}
