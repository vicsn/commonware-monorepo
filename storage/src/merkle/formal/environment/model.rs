//! The trusted shape of a peak, [`Peak`], and the honest structure, which production computes in
//! code that is not extracted: the digests and openings a structure whose leaf at each location
//! holds a given element has, by the same geometry as production. The honest digest of a subtree
//! is the one production's [`rebuild`] gives from all the leaves and no sibling, so the honest
//! opening, [`siblings`], only chooses which subtrees to rebuild. The honest list of nodes,
//! [`nodes_of`] and [`peak_nodes`], is a recursion of its own. The completeness claims in
//! [`super::super::claims`] say production accepts them, so these definitions are part of what
//! the claims mean and need review.

use super::super::super::proof::{
    element::{self, Nodes},
    multi::split,
    range::{Inputs, rebuild},
};
use alloc::vec::Vec;

/// The shape of a peak that a claim trusts: the subtree at `position` with `2^height` leaves,
/// the first at location `start`. Nothing checks that a structure has such a peak; the claims
/// stated over one say what holds if it does.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Peak {
    /// The position of the peak.
    pub position: u64,
    /// The height of the peak.
    pub height: u32,
    /// The location of the peak's first leaf.
    pub start: u64,
}

/// Appends to `out` the honest siblings, in left-first order, on the path from the subtree at
/// `position` with `2^height` leaves, the first at location `first`, down to its leaf at
/// `offset`: the digest that production's [`rebuild`] gives each subtree off the path from
/// `all`, which holds every leaf of the structure and no sibling. Returns whether [`rebuild`]
/// gave them all.
pub(crate) fn siblings<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    position: u64,
    height: u32,
    first: u64,
    all: &Inputs<'_, E, N::Digest>,
    offset: u64,
    out: &mut Vec<N::Digest>,
) -> bool {
    if height == 0 {
        return true;
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    let mut unused = Vec::new();
    if offset < half {
        if !siblings(nodes, left, height - 1, first, all, offset, out) {
            return false;
        }
        match rebuild(
            nodes,
            right,
            height - 1,
            first + half,
            all,
            0,
            false,
            &mut unused,
        ) {
            Ok((digest, _)) => {
                out.push(digest);
                true
            }
            Err(_) => false,
        }
    } else {
        match rebuild(nodes, left, height - 1, first, all, 0, false, &mut unused) {
            Ok((digest, _)) => out.push(digest),
            Err(_) => return false,
        }
        siblings(
            nodes,
            right,
            height - 1,
            first + half,
            all,
            offset - half,
            out,
        )
    }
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
    peaks: &[element::Peak],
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
