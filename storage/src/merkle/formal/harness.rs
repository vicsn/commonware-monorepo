//! Runs production's code for the claims in [`super::claims`]: an implementation of [`Nodes`]
//! with production's single-element layout, and production's `reconstruct` on one peak. The
//! claims hold for every implementation of [`Nodes`], so these need little review.
//!
//! [`extract`] holds the searches that find the collisions the claims report.

#[path = "harness/extract.rs"]
pub(crate) mod extract;

use super::super::proof::{
    element::{Error, Layout, Nodes, Peak, reconstruct},
    range::single_layout,
};
use alloc::vec::Vec;

/// `nodes` with the single-element layout that range verification reads: every operation but
/// `layout` is `nodes`' own, and `layout` is production's [`single_layout`]. Production's
/// `root_digest` over `Ranged` reads a one-element range proof as [`claims::single_range`]
/// relates, so every claim about `root_digest`, which holds for every [`Nodes`], holds for
/// single-element verification by `range_root`.
pub(crate) struct Ranged<'a, N> {
    /// The structure's nodes.
    pub(crate) nodes: &'a N,
}

impl<N: Nodes> Nodes for Ranged<'_, N> {
    type Digest = N::Digest;

    fn children(&self, position: u64, height: u32) -> (u64, u64) {
        self.nodes.children(position, height)
    }

    fn leaf_digest(&self, position: u64, element: &[u8]) -> Self::Digest {
        self.nodes.leaf_digest(position, element)
    }

    fn node_digest(
        &self,
        position: u64,
        left: &Self::Digest,
        right: &Self::Digest,
    ) -> Self::Digest {
        self.nodes.node_digest(position, left, right)
    }

    fn layout(&self, leaves: u64, inactive: usize, location: u64) -> Option<Layout> {
        single_layout(self.nodes, leaves, inactive, location)
    }

    fn fold(&self, acc: &Self::Digest, peak: &Self::Digest) -> Self::Digest {
        self.nodes.fold(acc, peak)
    }

    fn commit(&self, leaves: u64, inactive: usize, folded: &Self::Digest) -> Self::Digest {
        self.nodes.commit(leaves, inactive, folded)
    }

    fn backward(&self) -> bool {
        self.nodes.backward()
    }

    fn peaks(&self, leaves: u64) -> Option<Vec<Peak>> {
        self.nodes.peaks(leaves)
    }
}

/// The digest of the peak at `position` with `2^height` leaves, the first at `start`, when
/// `element` is the leaf at `location` and `siblings` are the digests of the other subtrees on
/// its path, in left-first order. Every sibling must be used.
pub(crate) fn peak_digest<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    location: u64,
    element: &[u8],
    siblings: &[N::Digest],
) -> Result<N::Digest, Error> {
    if height >= 64 || location < start || location - start >= 1u64 << height {
        return Err(Error::Outside);
    }
    match reconstruct(
        nodes,
        position,
        height,
        location - start,
        element,
        siblings,
        0,
    ) {
        None => Err(Error::MissingDigests),
        Some((digest, cursor)) => {
            if cursor == siblings.len() {
                Ok(digest)
            } else {
                Err(Error::ExtraDigests)
            }
        }
    }
}
