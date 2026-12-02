//! What single-element Merkle verification guarantees, stated in Rust and proved in Lean.
//!
//! Production verifies one element with `proof/element.rs`. This module states what holds
//! about it as Rust functions that return `true`; `verification/merkle` compiles this module
//! and `element.rs` unchanged, extracts them to Lean with Aeneas and proves that each claim
//! returns `true` on every input, for every [`Nodes`] whose operations return
//! (`Lawful` in `verification/merkle/lean/CommonwareMerkle/Assumptions.lean`). Digests are
//! compared by their bytes, so nothing is assumed about their `==`, and the hash is not assumed
//! collision resistant.
//!
//! An auditor reads this file, `element.rs` and the Lean statements in
//! `verification/merkle/lean/CommonwareMerkle.lean`:
//!
//! - The honest structure: [`subtree`] and [`siblings`] give the honest peak digest and opening,
//!   by the same geometry as production. [`peak_digest`] runs production's `reconstruct` on one
//!   peak.
//! - What a collision is: [`Collision`] and [`is_collision`].
//! - The claims:
//!   - [`completeness`]: the honest opening of every leaf of every peak is accepted and yields
//!     the peak's digest.
//!   - [`binding`]: two openings of different elements at the same location that yield the same
//!     peak digest give a hash collision.
//!   - [`root_binding`]: two single-element proofs of different elements at the same location
//!     that production's `root_digest` accepts with the same root give a hash collision, even if
//!     the proofs claim different leaf counts or inactive peaks.
//!
//! The claims find collisions with [`extract`], whose functions need no review: a claim returns
//! `true` only if `is_collision` accepts what they find. With the `fuzzing` feature, `fuzz`
//! runs the claims on production's MMR and MMB. The claims hold for every geometry, so they cover
//! every Merkle family. The code uses index loops and explicit matches, which Aeneas translates
//! without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

#[path = "spec/extract.rs"]
pub(crate) mod extract;
#[cfg(feature = "fuzzing")]
#[path = "spec/fuzz.rs"]
mod fuzz;

use super::proof::element::{Error, Nodes, reconstruct, root_digest};
use alloc::vec::Vec;
use extract::{extract, extract_root};
#[cfg(feature = "fuzzing")]
pub use fuzz::check_element_claims;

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

/// **Completeness.** For a structure whose leaf at each location `i` holds `elements[i]`, and
/// its peak at `position` with `2^height` leaves from location `start`, the honest opening of
/// the peak's leaf at `index` is accepted and yields the peak's digest.
pub(crate) fn completeness<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    elements: &[Vec<u8>],
    index: u64,
) -> bool
where
    N::Digest: AsRef<[u8]>,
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
        Ok(digest) => same(&digest, &peak),
        Err(_) => false,
    }
}

/// **Binding.** Two openings of different elements `a` and `b` at the same `location` of the
/// peak at `position` with `2^height` leaves from location `start`, which `peak_digest` accepts
/// with the same digest, yield a collision in the hash. Both openings are chosen by the
/// adversary; the peak's shape is trusted.
#[allow(clippy::too_many_arguments)]
pub(crate) fn binding<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    location: u64,
    a: &[u8],
    pa: &[N::Digest],
    b: &[u8],
    pb: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    if bytes_eq(a, b) {
        return true;
    }
    match (
        peak_digest(nodes, position, height, start, location, a, pa),
        peak_digest(nodes, position, height, start, location, b, pb),
    ) {
        (Ok(da), Ok(db)) => {
            if !same(&da, &db) {
                return true;
            }
            match extract(nodes, position, height, start, location, a, pa, b, pb) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **Root binding.** Two single-element proofs of different elements `a` and `b` at the same
/// `location` that production's `root_digest` accepts with the same root yield a collision in
/// the hash. Both proofs are chosen by the adversary, including the leaf counts `na` and `nb`
/// and the inactive peaks `ia` and `ib` they claim; nothing about the structure is trusted.
#[allow(clippy::too_many_arguments)]
pub(crate) fn root_binding<N: Nodes>(
    nodes: &N,
    location: u64,
    a: &[u8],
    na: u64,
    ia: usize,
    da: &[N::Digest],
    b: &[u8],
    nb: u64,
    ib: usize,
    db: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    // A slice of `usize::MAX` digests cannot exist; excluding it keeps the peak list's length
    // representable.
    if bytes_eq(a, b) || da.len() == usize::MAX || db.len() == usize::MAX {
        return true;
    }
    match (
        root_digest(nodes, na, ia, location, a, da),
        root_digest(nodes, nb, ib, location, b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            match extract_root(nodes, location, a, na, ia, da, b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}
