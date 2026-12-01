//! What single-element Merkle verification guarantees, stated in Rust and proved in Lean.
//!
//! Production verifies one element with `proof/element.rs`. This module states what holds
//! about it as Rust functions that return `true`; `verification/merkle` compiles this module
//! and `element.rs` unchanged, extracts them to Lean with Aeneas and proves the contracts that
//! hax generates from the `requires` and `ensures` attributes.
//!
//! An auditor reads this file and `element.rs`:
//!
//! - `lawful`, the only assumption: the geometry and the hash return, and `==` on digests is
//!   equality. The hash is not assumed collision resistant.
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
    let layout = forall(|(n, i, l): (u64, usize, u64)| {
        exists(|o: Option<super::element::Layout>| eq(nodes.layout(n, i, l), o))
    });
    let fold =
        forall(|(a, b): (N::Digest, N::Digest)| exists(|d: N::Digest| eq(nodes.fold(&a, &b), d)));
    let commit = forall(|(n, i, f): (u64, usize, N::Digest)| {
        exists(|d: N::Digest| eq(nodes.commit(n, i, &f), d))
    });
    let backward = exists(|o: bool| eq(nodes.backward(), o));

    and(
        and(and(children, leaf), and(node, equal)),
        and(and(layout, fold), and(commit, backward)),
    )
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

/// Two different inputs that one hash operation maps to the same digest, for the two elements
/// `a` and `b` that [`extract`] was given.
pub(crate) enum Collision<D> {
    /// `leaf_digest(p, a) == leaf_digest(p, b)` with `a != b`.
    Leaf(u64),
    /// `node_digest(p, w, x) == node_digest(p, y, z)` with `(w, x) != (y, z)`.
    Node(u64, D, D, D, D),
    /// `fold(w, x) == fold(y, z)` with `(w, x) != (y, z)`.
    Fold(D, D, D, D),
    /// `commit(n, i, f) == commit(m, j, g)` with `(n, i, f) != (m, j, g)`.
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
    N::Digest: PartialEq,
{
    match collision {
        Collision::Leaf(p) => !bytes_eq(a, b) && nodes.leaf_digest(p, a) == nodes.leaf_digest(p, b),
        Collision::Node(p, w, x, y, z) => {
            !(w == y && x == z) && nodes.node_digest(p, &w, &x) == nodes.node_digest(p, &y, &z)
        }
        Collision::Fold(w, x, y, z) => {
            !(w == y && x == z) && nodes.fold(&w, &x) == nodes.fold(&y, &z)
        }
        Collision::Commit(n, i, f, m, j, g) => {
            !(n == m && i == j && f == g) && nodes.commit(n, i, &f) == nodes.commit(m, j, &g)
        }
    }
}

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

/// **Binding.** Two openings of different elements `a` and `b` at the same `location` of the
/// peak at `position` with `2^height` leaves from location `start`, which `peak_digest` accepts
/// with the same digest, yield a collision in the hash. Both openings are chosen by the
/// adversary; the peak's shape is trusted.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(hax, hax_lib::requires(lawful(nodes)))]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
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
    N::Digest: PartialEq,
{
    if bytes_eq(a, b) {
        return true;
    }
    match (
        peak_digest(nodes, position, height, start, location, a, pa),
        peak_digest(nodes, position, height, start, location, b, pb),
    ) {
        (Ok(da), Ok(db)) => {
            if !(da == db) {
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
#[cfg_attr(hax, hax_lib::requires(lawful(nodes)))]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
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
    N::Digest: PartialEq,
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
            if !(ra == rb) {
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
