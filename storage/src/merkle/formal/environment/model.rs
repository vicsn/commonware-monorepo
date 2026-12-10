//! The trusted shape of a peak, [`Peak`], and the honest structure: the digests and openings a
//! structure whose leaf at each location holds a given element has. Production's range code
//! computes its digests from all the leaves and no sibling: [`rebuild`] gives the digest of a
//! subtree, and `range_root` over every location gives the root and, collecting, every node. The
//! model only chooses among them: [`siblings`] picks the subtrees off a path, and [`sort_nodes`]
//! orders the nodes by position. The completeness claims in [`super::super::claims`] say that the
//! single-element and multi-proof code accepts them, so these definitions are part of what the
//! claims mean and need review.

use super::super::super::proof::{
    element::Nodes,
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

/// Appends to `out_positions` and `out_digests` the position and digest of each of `nodes[i..]`,
/// placed before the first position in `out_positions` that is not below it. If the positions are
/// distinct, `out_positions` ascends, and so does a list that the pairs were appended to if it
/// ascended before.
pub(crate) fn sort_nodes<D: Copy>(
    nodes: &[(u64, D)],
    i: usize,
    out_positions: &mut Vec<u64>,
    out_digests: &mut Vec<D>,
) {
    if i >= nodes.len() {
        return;
    }
    let (position, digest) = nodes[i];
    let at = split(out_positions, 0, out_positions.len(), position);
    if at >= out_positions.len() || at >= out_digests.len() {
        out_positions.push(position);
        out_digests.push(digest);
    } else {
        out_positions.insert(at, position);
        out_digests.insert(at, digest);
    }
    sort_nodes(nodes, i + 1, out_positions, out_digests);
}
