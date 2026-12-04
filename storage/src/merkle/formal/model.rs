//! The honest structure, which production computes in code that is not extracted: the digests
//! and openings a structure whose leaf at each location holds a given element has, by the same
//! geometry as production. The completeness claims in [`super::claims`] say production accepts
//! them, so these definitions are part of what the claims mean and need review.

use super::{
    super::proof::{
        element::{Nodes, Peak},
        multi::split,
    },
    claims::terms::bytes_eq,
};
use alloc::vec::Vec;

/// The digest of the honest subtree at `position` with `2^height` leaves, whose elements are
/// `elements[first..first + 2^height]`.
pub(crate) fn subtree<N: Nodes>(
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
pub(crate) fn siblings<N: Nodes>(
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
pub(crate) const fn fills(height: u32, start: u64, elements: &[Vec<u8>]) -> bool {
    let len = elements.len() as u64;
    height < 64 && start <= len && 1u64 << height <= len - start
}

/// Appends to `positions` and `digests`, in postorder, every node of the honest subtree at
/// `position` with `2^height` leaves, whose elements are `elements[first..first + 2^height]`,
/// and returns the digest of its root. The first node pushed is the subtree's leftmost leaf and
/// the last its root.
pub(crate) fn nodes_of<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    elements: &[Vec<u8>],
    first: u64,
    positions: &mut Vec<u64>,
    digests: &mut Vec<N::Digest>,
) -> N::Digest {
    let digest = if height == 0 {
        nodes.leaf_digest(position, &elements[first as usize])
    } else {
        let (left, right) = nodes.children(position, height);
        let half = 1u64 << (height - 1);
        let left = nodes_of(nodes, left, height - 1, elements, first, positions, digests);
        let right = nodes_of(
            nodes,
            right,
            height - 1,
            elements,
            first + half,
            positions,
            digests,
        );
        nodes.node_digest(position, &left, &right)
    };
    positions.push(position);
    digests.push(digest);
    digest
}

/// Appends to `out_positions` and `out_digests` the pairs of `positions[i..]` and `digests[i..]`,
/// each placed before the first position in `out_positions` that is not below it. If the
/// positions are distinct, `out_positions` ascends, and so does a list that the pairs were
/// appended to if it ascended before. Ends when either list is exhausted.
pub(crate) fn sort_nodes<D: Copy>(
    positions: &[u64],
    digests: &[D],
    i: usize,
    out_positions: &mut Vec<u64>,
    out_digests: &mut Vec<D>,
) {
    if i >= positions.len() || i >= digests.len() {
        return;
    }
    let position = positions[i];
    let at = split(out_positions, 0, out_positions.len(), position);
    if at >= out_positions.len() || at >= out_digests.len() {
        out_positions.push(position);
        out_digests.push(digests[i]);
    } else {
        out_positions.insert(at, position);
        out_digests.insert(at, digests[i]);
    }
    sort_nodes(positions, digests, i + 1, out_positions, out_digests);
}

/// Appends to `positions` and `digests` the nodes of every peak of `peaks[k..]`, oldest first as
/// [`nodes_of`] gives them, and to `list` the digests of the peaks.
pub(crate) fn peak_nodes<N: Nodes>(
    nodes: &N,
    peaks: &[Peak],
    k: usize,
    elements: &[Vec<u8>],
    positions: &mut Vec<u64>,
    digests: &mut Vec<N::Digest>,
    list: &mut Vec<N::Digest>,
) {
    if k >= peaks.len() {
        return;
    }
    let peak = &peaks[k];
    let digest = nodes_of(
        nodes,
        peak.position,
        peak.height,
        elements,
        peak.start,
        positions,
        digests,
    );
    list.push(digest);
    peak_nodes(nodes, peaks, k + 1, elements, positions, digests, list);
}

/// Whether, from index `k` on, each `chosen[k]` holds the bytes of the element of `elements` at
/// `locations[k]`, a location inside `elements`. A `chosen` shorter than `locations` fails.
pub(crate) fn selects<E: AsRef<[u8]>>(
    chosen: &[E],
    locations: &[u64],
    elements: &[Vec<u8>],
    k: usize,
) -> bool {
    if k >= locations.len() {
        return true;
    }
    if k >= chosen.len() {
        return false;
    }
    let location = locations[k];
    if location >= elements.len() as u64 {
        return false;
    }
    if !bytes_eq(chosen[k].as_ref(), &elements[location as usize]) {
        return false;
    }
    selects(chosen, locations, elements, k + 1)
}
