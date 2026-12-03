//! What single-element Merkle verification guarantees, stated in Rust and proved in Lean.
//!
//! Production verifies one element with `proof/element.rs`. This module states what holds
//! about it as Rust functions that return `true`; `verification/merkle` compiles this module
//! and `element.rs` unchanged, extracts them to Lean with Aeneas and proves that every function
//! of [`claims`] returns `true` on every input, for every implementation of its traits
//! ([`Nodes`], and `AsRef<[u8]>` for digests) whose functions return. Digests are compared by
//! their bytes, so nothing is assumed about their `==`, and the hash is not assumed collision
//! resistant.
//!
//! An auditor reads only Rust: this file, [`claims`] and `element.rs`.
//!
//! - The honest structure: [`subtree`] and [`siblings`] give the honest peak digest and opening,
//!   by the same geometry as production. [`peak_digest`] runs production's `reconstruct` on one
//!   peak.
//! - What a collision is: [`Collision`] and [`is_collision`].
//! - The claims, each function of [`claims`]:
//!   - [`claims::completeness`]: the honest opening of every leaf of every peak is accepted and
//!     yields the peak's digest.
//!   - [`claims::binding`]: two openings of different elements at the same location that yield
//!     the same peak digest give a hash collision.
//!   - [`claims::root_binding`]: two single-element proofs of different elements at the same
//!     location that production's `root_digest` accepts with the same root give a hash
//!     collision, even if the proofs claim different leaf counts or inactive peaks.
//!
//! The claims find collisions with [`extract`], whose functions need no review: a claim returns
//! `true` only if `is_collision` accepts what they find. With the `fuzzing` feature, `fuzz`
//! runs the claims on production's MMR and MMB. The claims hold for every geometry, so they cover
//! every Merkle family. The code uses index loops and explicit matches, which Aeneas translates
//! without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

#[path = "spec/claims.rs"]
pub(crate) mod claims;
#[path = "spec/extract.rs"]
pub(crate) mod extract;
#[cfg(feature = "fuzzing")]
#[path = "spec/fuzz.rs"]
mod fuzz;

use super::proof::{
    element::{Error, Layout, Nodes, Peak, reconstruct},
    multi::split,
    range::single_layout,
};
use alloc::vec::Vec;
#[cfg(feature = "fuzzing")]
pub use fuzz::{
    check_element_claims, check_multi_claims, check_multi_completeness, check_multi_verifier,
    check_range_claims, multi_completeness_applies,
};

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

    fn node_digest(&self, position: u64, left: &Self::Digest, right: &Self::Digest) -> Self::Digest {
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

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
pub(crate) const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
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

/// Whether digests `a` and `b` have the same bytes.
pub(crate) fn same<D: AsRef<[u8]>>(a: &D, b: &D) -> bool {
    bytes_eq(a.as_ref(), b.as_ref())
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

/// Whether some entry of `values[i..]` is not below the entry after it, so `values[i..]` is not
/// strictly ascending.
pub(crate) fn descends(values: &[u64], i: usize) -> bool {
    if i + 1 >= values.len() {
        return false;
    }
    if values[i] >= values[i + 1] {
        return true;
    }
    descends(values, i + 1)
}

/// Two different inputs that one hash operation maps to the same digest, for the two elements
/// `a` and `b` that [`extract`] was given.
pub(crate) enum Collision<D> {
    /// `leaf_digest(p, a)` and `leaf_digest(p, b)` have the same bytes, with `a != b`.
    Leaf(u64),
    /// `node_digest(p, w, x)` and `node_digest(p, y, z)` have the same bytes, with `(w, x)` and
    /// `(y, z)` differing in bytes.
    Node(u64, D, D, D, D),
    /// `fold(w, x)` and `fold(y, z)` have the same bytes, with `(w, x)` and `(y, z)` differing in
    /// bytes.
    Fold(D, D, D, D),
    /// `commit(n, i, f)` and `commit(m, j, g)` have the same bytes, with `(n, i, f)` and
    /// `(m, j, g)` differing.
    Commit(u64, usize, D, u64, usize, D),
}

/// Whether `collision` really is a collision of `nodes`' hash, for the elements `a` and `b`.
pub(crate) fn is_collision<N: Nodes>(
    nodes: &N,
    a: &[u8],
    b: &[u8],
    collision: Collision<N::Digest>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    match collision {
        Collision::Leaf(p) => {
            !bytes_eq(a, b) && same(&nodes.leaf_digest(p, a), &nodes.leaf_digest(p, b))
        }
        Collision::Node(p, w, x, y, z) => {
            !(same(&w, &y) && same(&x, &z))
                && same(&nodes.node_digest(p, &w, &x), &nodes.node_digest(p, &y, &z))
        }
        Collision::Fold(w, x, y, z) => {
            !(same(&w, &y) && same(&x, &z)) && same(&nodes.fold(&w, &x), &nodes.fold(&y, &z))
        }
        Collision::Commit(n, i, f, m, j, g) => {
            !(n == m && i == j && same(&f, &g))
                && same(&nodes.commit(n, i, &f), &nodes.commit(m, j, &g))
        }
    }
}
