//! Formal statements about single-element verification in [`super::element`].
//!
//! Each claim is a function that returns `true` on every input that satisfies its `requires`.
//! `verification/merkle` compiles this file and `element.rs` unchanged and extracts both to Lean,
//! where the contracts that hax generates from the `requires` and `ensures` attributes are
//! proved. The tests below run the same claims against production's geometries and SHA-256.
//!
//! - [`completeness`]: the honest opening of every leaf of every peak is accepted and yields
//!   the peak's digest.
//! - [`soundness`]: an opening that yields the digest of an honest peak carries the element
//!   stored at the claimed location, if the hash is ideal.
//!
//! The assumptions are `lawful` and `ideal`. Both claims hold for every geometry
//! `Nodes::children`, so they cover every Merkle family. The code uses index loops and explicit
//! matches, which Aeneas translates without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else)]

use super::element::{Nodes, peak_digest};
use alloc::vec::Vec;

/// The hash and the geometry return on every input, and `==` on digests decides equality.
#[cfg(hax)]
fn lawful<N: Nodes>(nodes: &N) -> hax_lib::Prop
where
    N::Digest: PartialEq,
{
    use hax_lib::prop::constructors::{and, eq, exists, forall, from_bool};

    let children =
        forall(|(p, h): (u64, u32)| exists(|(l, r): (u64, u64)| eq(nodes.children(p, h), (l, r))));
    let leaf = forall(|(p, e): (u64, &[u8])| exists(|d: N::Digest| eq(nodes.leaf_digest(p, e), d)));
    let node = forall(|(p, a, b): (u64, N::Digest, N::Digest)| {
        exists(|d: N::Digest| eq(nodes.node_digest(p, &a, &b), d))
    });
    let equal = forall(|(a, b): (N::Digest, N::Digest)| eq(from_bool(a == b), eq(a, b)));

    and(and(children, leaf), and(node, equal))
}

/// The hash is ideal: at a given position, a digest determines the element of a leaf and the
/// digests of a node's children.
#[cfg(hax)]
fn ideal<N: Nodes>(nodes: &N) -> hax_lib::Prop {
    use hax_lib::prop::constructors::{and, eq, forall, implies};

    let leaf = forall(|(p, a, b): (u64, &[u8], &[u8])| {
        implies(
            eq(nodes.leaf_digest(p, a), nodes.leaf_digest(p, b)),
            eq(a, b),
        )
    });
    let node = forall(
        |(p, a, b, c, d): (u64, N::Digest, N::Digest, N::Digest, N::Digest)| {
            implies(
                eq(nodes.node_digest(p, &a, &b), nodes.node_digest(p, &c, &d)),
                and(eq(a, c), eq(b, d)),
            )
        },
    );

    and(leaf, node)
}

/// The digest of the honest subtree at `position` with `2^height` leaves, whose elements are
/// `elements[first..first + 2^height]`.
fn subtree<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    elements: &[Vec<u8>],
    first: u64,
) -> N::Digest {
    if height == 0 {
        return nodes.leaf_digest(position, &elements[first as usize]);
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    let left = subtree(nodes, left, height - 1, elements, first);
    let right = subtree(nodes, right, height - 1, elements, first + half);
    nodes.node_digest(position, &left, &right)
}

/// Appends to `out` the honest siblings, in left-first order, on the path from the subtree at
/// `position` with `2^height` leaves, whose elements are `elements[first..first + 2^height]`,
/// down to its leaf at `offset`.
fn siblings<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    elements: &[Vec<u8>],
    first: u64,
    offset: u64,
    out: &mut Vec<N::Digest>,
) {
    if height == 0 {
        return;
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    if offset < half {
        siblings(nodes, left, height - 1, elements, first, offset, out);
        out.push(subtree(nodes, right, height - 1, elements, first + half));
    } else {
        out.push(subtree(nodes, left, height - 1, elements, first));
        siblings(
            nodes,
            right,
            height - 1,
            elements,
            first + half,
            offset - half,
            out,
        );
    }
}

/// Whether the `2^height` leaves of a peak whose first leaf is at location `start` are among
/// `elements`, the leaves of the structure indexed by location.
const fn fills(height: u32, start: u64, elements: &[Vec<u8>]) -> bool {
    let len = elements.len() as u64;
    height < 64 && start <= len && 1u64 << height <= len - start
}

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

// Lean proves that these claims return true on every input when their `requires` holds.

/// **Completeness.** For a structure whose leaf at each location `i` holds `elements[i]`, and
/// its peak at `position` with `2^height` leaves from location `start`, the honest opening of
/// the peak's leaf at `index` is accepted and yields the peak's digest.
#[cfg_attr(hax, hax_lib::requires(lawful(nodes)))]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub(crate) fn completeness<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    elements: &[Vec<u8>],
    index: u64,
) -> bool
where
    N::Digest: PartialEq,
{
    if !fills(height, start, elements) || index >= 1u64 << height {
        return true;
    }
    let peak = subtree(nodes, position, height, elements, start);
    let mut path = Vec::new();
    siblings(nodes, position, height, elements, start, index, &mut path);
    match peak_digest(
        nodes,
        position,
        height,
        start,
        start + index,
        &elements[(start + index) as usize],
        &path,
    ) {
        Ok(digest) => digest == peak,
        Err(_) => false,
    }
}

/// **Soundness.** For a structure whose leaf at each location `i` holds `elements[i]`, and its
/// peak at `position` with `2^height` leaves from location `start`, any opening of `element` at `location` that yields the peak's digest has
/// `location` inside the peak and `element` equal to the element stored there. The opening's
/// `path` is chosen by the adversary.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(
    hax,
    hax_lib::requires(hax_lib::prop::constructors::and(lawful(nodes), ideal(nodes)))
)]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub(crate) fn soundness<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    elements: &[Vec<u8>],
    location: u64,
    element: &[u8],
    path: &[N::Digest],
) -> bool
where
    N::Digest: PartialEq,
{
    if !fills(height, start, elements) {
        return true;
    }
    let peak = subtree(nodes, position, height, elements, start);
    match peak_digest(nodes, position, height, start, location, element, path) {
        Err(_) => true,
        Ok(digest) => {
            if !(digest == peak) {
                return true;
            }
            location < elements.len() as u64 && bytes_eq(element, &elements[location as usize])
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::{
        Bagging::{BackwardFold, ForwardFold},
        Family, Location,
        hasher::Standard,
        mem::Mem,
        mmb, mmr,
        proof::FamilyNodes,
    };
    use commonware_cryptography::{Sha256, sha256};
    use commonware_utils::test_rng;
    use rand::RngExt as _;

    type D = sha256::Digest;
    type H = Standard<Sha256>;

    fn build<F: Family>(hasher: &H, elements: &[Vec<u8>]) -> Mem<F, D> {
        let mut mem = Mem::new();
        let batch = {
            let mut batch = mem.new_batch();
            for element in elements {
                batch = batch.add(hasher, element);
            }
            batch.merkleize(&mem, hasher)
        };
        mem.apply_batch(&batch).unwrap();
        mem
    }

    fn honest_path<N: Nodes>(
        nodes: &N,
        position: u64,
        height: u32,
        elements: &[Vec<u8>],
        start: u64,
        index: u64,
    ) -> Vec<N::Digest> {
        let mut path = Vec::new();
        siblings(nodes, position, height, elements, start, index, &mut path);
        path
    }

    /// The claims return `true` on every peak of production structures, for honest openings and
    /// for openings with an adversarial location, element and siblings.
    fn claims_hold<F: Family>() {
        let mut rng = test_rng();
        for bagging in [ForwardFold, BackwardFold] {
            let hasher = H::new(bagging);
            let nodes = FamilyNodes::<F, H>::new(&hasher);
            for n in 1u64..=40 {
                let elements: Vec<Vec<u8>> = (0..n).map(|i| i.to_be_bytes().to_vec()).collect();
                let mem = build::<F>(&hasher, &elements);
                let mut start = 0u64;
                for (position, height) in F::peaks(mem.size()) {
                    let width = 1u64 << height;
                    let digest = subtree(&nodes, *position, height, &elements, start);
                    assert_eq!(mem.get_node(position), Some(digest), "n={n}");
                    for index in 0..width {
                        assert!(completeness(
                            &nodes, *position, height, start, &elements, index
                        ));
                        let path = honest_path(&nodes, *position, height, &elements, start, index);
                        let location = start + index;
                        let stored = &elements[location as usize];
                        assert!(soundness(
                            &nodes, *position, height, start, &elements, location, stored, &path
                        ));

                        // An adversarial opening: shifted location, other element, and tampered,
                        // shortened or extended siblings.
                        let location = (location + rng.random_range(0..3)).saturating_sub(1);
                        let element = if rng.random_bool(0.5) {
                            stored.clone()
                        } else {
                            rng.random::<u64>().to_be_bytes().to_vec()
                        };
                        let mut path = path;
                        match rng.random_range(0..4) {
                            0 if !path.is_empty() => {
                                let i = rng.random_range(0..path.len());
                                path[i].0[rng.random_range(0..32)] ^= 1;
                            }
                            1 => {
                                path.pop();
                            }
                            2 => path.push(digest),
                            _ => {}
                        }
                        assert!(soundness(
                            &nodes, *position, height, start, &elements, location, &element, &path
                        ));
                    }
                    start += width;
                }
                assert_eq!(start, n);
            }
        }
    }

    #[test]
    fn mmr_claims_hold() {
        claims_hold::<mmr::Family>();
    }

    #[test]
    fn mmb_claims_hold() {
        claims_hold::<mmb::Family>();
    }

    /// In an MMR with one peak, production's proof is the spec's honest opening, and production
    /// accepts a tampered opening exactly when `peak_digest` yields the peak.
    #[test]
    fn single_peak_mmr_proofs_are_spec_openings() {
        let hasher = H::new(ForwardFold);
        let nodes = FamilyNodes::<mmr::Family, H>::new(&hasher);
        for height in 0..=6u32 {
            let elements: Vec<Vec<u8>> = (0..1u64 << height)
                .map(|i| i.to_be_bytes().to_vec())
                .collect();
            let mem = build::<mmr::Family>(&hasher, &elements);
            let root = mem.root(&hasher, 0).unwrap();
            let position = *mem.size() - 1;
            let peak = subtree(&nodes, position, height, &elements, 0);
            for index in 0..elements.len() as u64 {
                let proof = mem.proof(&hasher, Location::new(index), 0).unwrap();
                assert_eq!(
                    proof.digests,
                    honest_path(&nodes, position, height, &elements, 0, index)
                );
                let accepts = |location: u64, element: &[u8], digests: &[D]| {
                    let mut tampered = proof.clone();
                    tampered.digests = digests.to_vec();
                    let production = tampered.verify_element_inclusion(
                        &hasher,
                        Location::new(location),
                        element,
                        &root,
                    );
                    let spec = peak_digest(&nodes, position, height, 0, location, element, digests)
                        == Ok(peak);
                    assert_eq!(production, spec);
                    production
                };
                let element = &elements[index as usize];
                assert!(accepts(index, element, &proof.digests));
                assert!(!accepts(index, b"other", &proof.digests));
                let other = (index + 1) % elements.len() as u64;
                assert_eq!(accepts(other, element, &proof.digests), other == index);
                let mut longer = proof.digests.clone();
                longer.push(peak);
                assert!(!accepts(index, element, &longer));
                if !proof.digests.is_empty() {
                    assert!(!accepts(index, element, &proof.digests[1..]));
                }
                for i in 0..proof.digests.len() {
                    let mut swapped = proof.digests.clone();
                    swapped[i] = peak;
                    assert!(!accepts(index, element, &swapped));
                }
            }
        }
    }
}
