//! Tests that tie the statements to production: the spec's honest subtree and siblings are what
//! production's MMR stores and proves, and the claims return `true` on sampled inputs.

use super::*;
use commonware_cryptography::{Sha256, sha256::Digest};
use commonware_storage::merkle::{
    Bagging, Family as _,
    hasher::Hasher as _,
    mmr::{Family, Location, Position, StandardHasher, mem::Mmr},
};
use proptest::prelude::*;

/// Production's MMR geometry and SHA-256 hashing.
struct Production(StandardHasher<Sha256>);

impl Nodes for Production {
    type Digest = Digest;

    fn children(&self, position: u64, height: u32) -> (u64, u64) {
        let (left, right) = Family::children(Position::new(position), height);
        (*left, *right)
    }

    fn leaf_digest(&self, position: u64, element: &[u8]) -> Digest {
        self.0.leaf_digest(Position::new(position), element)
    }

    fn node_digest(&self, position: u64, left: &Digest, right: &Digest) -> Digest {
        self.0.node_digest(Position::new(position), left, right)
    }
}

fn elements(height: u32) -> Vec<Vec<u8>> {
    (0..1u32 << height)
        .map(|i| format!("element {i}").into_bytes())
        .collect()
}

#[test]
fn spec_matches_production_mmr() {
    for bagging in [Bagging::ForwardFold, Bagging::BackwardFold] {
        let nodes = Production(StandardHasher::new(bagging));
        for height in 0..=7 {
            let elements = elements(height);
            let mut mmr = Mmr::new();
            let batch = {
                let mut batch = mmr.new_batch();
                for element in &elements {
                    batch = batch.add(&nodes.0, element);
                }
                batch.merkleize(&mmr, &nodes.0)
            };
            mmr.apply_batch(&batch).unwrap();
            let root = mmr.root(&nodes.0, 0).unwrap();

            // A tree of 2^height leaves is one peak, the last node.
            let peak_position = *mmr.size() - 1;
            let peak = subtree(&nodes, peak_position, height, &elements, 0);
            assert_eq!(mmr.get_node(Position::new(peak_position)), Some(peak));

            for index in 0..elements.len() as u64 {
                let proof = mmr.proof(&nodes.0, Location::new(index), 0).unwrap();
                let mut path = Vec::new();
                siblings(
                    &nodes,
                    peak_position,
                    height,
                    &elements,
                    0,
                    index,
                    &mut path,
                );
                assert_eq!(proof.digests, path);
                assert!(proof.verify_element_inclusion(
                    &nodes.0,
                    Location::new(index),
                    &elements[index as usize],
                    &root,
                ));
                assert!(completeness(
                    &nodes,
                    peak_position,
                    height,
                    0,
                    &elements,
                    index
                ));
                assert!(soundness(
                    &nodes,
                    peak_position,
                    height,
                    0,
                    &elements,
                    index,
                    &elements[index as usize],
                    &path,
                ));
            }
        }
    }
}

#[test]
fn production_rejects_tampered_openings() {
    let nodes = Production(StandardHasher::new(Bagging::ForwardFold));
    let height = 4;
    let elements = elements(height);
    let mut mmr = Mmr::new();
    let batch = {
        let mut batch = mmr.new_batch();
        for element in &elements {
            batch = batch.add(&nodes.0, element);
        }
        batch.merkleize(&mmr, &nodes.0)
    };
    mmr.apply_batch(&batch).unwrap();
    let root = mmr.root(&nodes.0, 0).unwrap();
    let peak_position = *mmr.size() - 1;
    let peak = subtree(&nodes, peak_position, height, &elements, 0);

    for index in 0..elements.len() as u64 {
        let proof = mmr.proof(&nodes.0, Location::new(index), 0).unwrap();
        let accepts = |location: u64, element: &[u8], digests: &[Digest]| {
            let mut tampered = proof.clone();
            tampered.digests = digests.to_vec();
            let production = tampered.verify_element_inclusion(
                &nodes.0,
                Location::new(location),
                element,
                &root,
            );
            let extracted =
                peak_digest(&nodes, peak_position, height, 0, location, element, digests)
                    == Ok(peak);
            assert_eq!(production, extracted);
            production
        };
        let element = &elements[index as usize];
        assert!(accepts(index, element, &proof.digests));
        assert!(!accepts(index, b"other", &proof.digests));
        assert!(!accepts((index + 1) % 16, element, &proof.digests));
        let mut longer = proof.digests.clone();
        longer.push(peak);
        assert!(!accepts(index, element, &longer));
        assert!(!accepts(index, element, &proof.digests[1..]));
        for i in 0..proof.digests.len() {
            let mut swapped = proof.digests.clone();
            swapped[i] = peak;
            assert!(!accepts(index, element, &swapped));
        }
    }
}

/// A toy hash with a small digest, so that the claims run on many shapes quickly.
struct Toy;

fn mix(mut x: u64, bytes: &[u8]) -> u64 {
    for b in bytes {
        x = (x ^ u64::from(*b)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    x
}

impl Nodes for Toy {
    type Digest = u64;

    fn children(&self, position: u64, height: u32) -> (u64, u64) {
        (position - (1 << height), position - 1)
    }

    fn leaf_digest(&self, position: u64, element: &[u8]) -> u64 {
        mix(mix(0xcbf2_9ce4_8422_2325, &position.to_be_bytes()), element)
    }

    fn node_digest(&self, position: u64, left: &u64, right: &u64) -> u64 {
        let x = mix(0x8422_2325_cbf2_9ce4, &position.to_be_bytes());
        mix(mix(x, &left.to_be_bytes()), &right.to_be_bytes())
    }
}

proptest! {
    #[test]
    fn claims_hold(
        height in 0u32..6,
        seed in any::<u64>(),
        index in any::<u64>(),
        location in any::<u64>(),
        element in proptest::collection::vec(any::<u8>(), 0..4),
        flip in any::<usize>(),
    ) {
        let elements: Vec<Vec<u8>> = (0..1u64 << height)
            .map(|i| (seed ^ i).to_be_bytes().to_vec())
            .collect();
        let position = (2u64 << height) - 2;
        let start = seed % 1024;
        let index = index % elements.len() as u64;
        prop_assert!(completeness(&Toy, position, height, start, &elements, index));

        let mut path = Vec::new();
        siblings(&Toy, position, height, &elements, 0, index, &mut path);
        let location = start + location % (elements.len() as u64 + 2);
        prop_assert!(soundness(&Toy, position, height, start, &elements, location, &element, &path));
        if !path.is_empty() {
            let mut tampered = path.clone();
            let i = flip % tampered.len();
            tampered[i] ^= 1;
            prop_assert!(soundness(
                &Toy, position, height, start, &elements, start + index, &elements[index as usize],
                &tampered,
            ));
        }
    }
}
