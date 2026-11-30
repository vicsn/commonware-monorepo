//! Reconstruction of a peak's digest from one element and the sibling digests on its path.
//!
//! Single-element verification runs this instead of the general range reconstruction. The file
//! depends on nothing else in the crate, so that `verification/merkle` can compile it unchanged
//! and extract it to Lean with Aeneas. It uses plain integers, explicit matches instead of `?`,
//! and no iterator adapters, which Aeneas translates without hand-written models.

/// Geometry and hashing of the nodes of one Merkle family.
pub(crate) trait Nodes {
    /// Digest of a node.
    type Digest: Copy;

    /// Positions of the two children of the node at `position`, whose subtree has `2^height`
    /// leaves.
    fn children(&self, position: u64, height: u32) -> (u64, u64);

    /// Digest of the leaf at `position` holding `element`.
    fn leaf_digest(&self, position: u64, element: &[u8]) -> Self::Digest;

    /// Digest of the node at `position` whose children have digests `left` and `right`.
    fn node_digest(&self, position: u64, left: &Self::Digest, right: &Self::Digest)
    -> Self::Digest;
}

/// Why a single-element opening of a peak was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    /// The location is not one of the peak's leaves.
    Outside,
    /// The opening has fewer sibling digests than the path needs.
    MissingDigests,
    /// The opening has more sibling digests than the path needs.
    ExtraDigests,
}

/// The digest of the perfect subtree at `position` with `2^height` leaves, when `element` is
/// its leaf at `offset` from the left and the other subtrees on the path have the digests
/// `siblings[cursor..]`, read in left-first order. Returns the digest and the index of the first
/// unread sibling, or `None` if `siblings` runs out.
///
/// The caller ensures that `height < 64` and `offset < 2^height`.
#[allow(clippy::question_mark, clippy::too_many_arguments)]
fn reconstruct<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    offset: u64,
    element: &[u8],
    siblings: &[N::Digest],
    cursor: usize,
) -> Option<(N::Digest, usize)> {
    if height == 0 {
        return Some((nodes.leaf_digest(position, element), cursor));
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    if offset < half {
        let (digest, cursor) =
            match reconstruct(nodes, left, height - 1, offset, element, siblings, cursor) {
                Some(result) => result,
                None => return None,
            };
        if cursor >= siblings.len() {
            return None;
        }
        Some((
            nodes.node_digest(position, &digest, &siblings[cursor]),
            cursor + 1,
        ))
    } else {
        if cursor >= siblings.len() {
            return None;
        }
        let sibling = siblings[cursor];
        let (digest, cursor) = match reconstruct(
            nodes,
            right,
            height - 1,
            offset - half,
            element,
            siblings,
            cursor + 1,
        ) {
            Some(result) => result,
            None => return None,
        };
        Some((nodes.node_digest(position, &sibling, &digest), cursor))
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
