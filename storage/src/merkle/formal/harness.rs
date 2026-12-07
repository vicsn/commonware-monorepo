//! Runs production's code for the claims in [`super::claims`]: an implementation of [`Nodes`]
//! with production's single-element layout, and production's `reconstruct` on one peak. The
//! claims hold for every implementation of [`Nodes`], so these need little review.

use super::super::{
    overlay::{Record, Store, overwrite},
    proof::{
        element::{Error, Layout, Nodes, Peak, reconstruct},
        range::single_layout,
    },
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

/// The nodes of a structure held in vectors, for [`claims::overlay_matches_apply`]: the retained
/// nodes from position `boundary` on, and the pinned nodes below it by position. Production's
/// [`Store`] for `Mem` holds them in a `VecDeque` and a `BTreeMap`.
pub(crate) struct Plain<D> {
    /// Position of the first retained node.
    pub(crate) boundary: u64,
    /// The retained nodes, from `boundary` on.
    pub(crate) nodes: Vec<D>,
    /// The pinned nodes and their positions.
    pub(crate) pinned: Vec<(u64, D)>,
}

impl<D: Copy> Store<D> for Plain<D> {
    fn boundary(&self) -> u64 {
        self.boundary
    }

    fn retained(&self, index: u64) -> Option<D> {
        if index < self.nodes.len() as u64 {
            Some(self.nodes[index as usize])
        } else {
            None
        }
    }

    fn set_retained(&mut self, index: u64, digest: D) {
        self.nodes[index as usize] = digest;
    }

    fn pinned(&self, pos: u64) -> Option<D> {
        entry(&self.pinned, pos, 0)
    }

    fn set_pinned(&mut self, pos: u64, digest: D) {
        let mut i = 0;
        while i < self.pinned.len() {
            if self.pinned[i].0 == pos {
                self.pinned[i].1 = digest;
            }
            i += 1;
        }
    }

    fn append(&mut self, digests: &[D]) {
        let mut i = 0;
        while i < digests.len() {
            self.nodes.push(digests[i]);
            i += 1;
        }
    }
}

/// One batch's changes held in vectors, for [`claims::overlay_matches_apply`]. Production's
/// [`Record`] for a batch's record holds the overwrites in a hash map.
pub(crate) struct Changes<D> {
    /// Number of nodes before the changes.
    pub(crate) parent_size: u64,
    /// The nodes the batch appends.
    pub(crate) appended: Vec<D>,
    /// The nodes the batch overwrites and their positions, in the order they are written.
    pub(crate) overwrites: Vec<(u64, D)>,
}

impl<D: Copy> Record<D> for Changes<D> {
    fn parent_size(&self) -> u64 {
        self.parent_size
    }

    fn appended(&self) -> &[D] {
        &self.appended
    }

    fn overwritten(&self, pos: u64) -> Option<D> {
        entry(&self.overwrites, pos, 0)
    }

    fn write_overwrites<S: Store<D>>(&self, store: &mut S) {
        let mut i = 0;
        while i < self.overwrites.len() {
            let (pos, digest) = self.overwrites[i];
            overwrite(store, pos, digest);
            i += 1;
        }
    }
}

/// The digest of the first of `entries[i..]` at `pos`, if any.
pub(crate) fn entry<D: Copy>(entries: &[(u64, D)], pos: u64, i: usize) -> Option<D> {
    if i >= entries.len() {
        return None;
    }
    if entries[i].0 == pos {
        return Some(entries[i].1);
    }
    entry(entries, pos, i + 1)
}
