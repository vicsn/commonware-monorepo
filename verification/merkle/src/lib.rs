//! Formal statements about the verification of single-element inclusion proofs.
//!
//! Production checks one element against a Merkle structure by rebuilding the digest of the peak
//! that holds it ([`element::peak_digest`]) and then bagging the peaks into a root. This crate
//! compiles production's `storage/src/merkle/proof/element.rs` unchanged and states, in Rust,
//! what Lean proves about it:
//!
//! - [`completeness`]: the honest opening of every leaf of every peak is accepted and yields
//!   the peak's digest.
//! - [`soundness`]: an opening that yields the digest of an honest peak carries the element
//!   stored at the claimed location, if the hash is ideal.
//!
//! An auditor reads this file and `element.rs`. Each claim is a function that returns `true` on
//! every input that satisfies its `requires`; Lean proves the contract that hax generates from
//! the `requires` and `ensures` attributes. The assumptions are [`lawful`] and [`ideal`]. Both
//! claims hold for every geometry `Nodes::children`, so they cover every Merkle family.
//!
//! The code uses index loops and explicit matches, which Aeneas translates without hand-written
//! models.

#![allow(dead_code)]

#[path = "../../../storage/src/merkle/proof/element.rs"]
mod element;

use element::{Nodes, peak_digest};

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

    and(and(children, leaf), and(node, equal))
}

/// The hash is ideal: at a given position, a digest determines the element of a leaf and the
/// digests of a node's children.
#[cfg(hax)]
fn ideal<N: Nodes>(nodes: &N) -> hax_lib::Prop {
    use hax_lib::prop::constructors::{and, eq, forall, implies};

    let leaf = forall(|(p, a, b): (u64, &[u8], &[u8])| {
        implies(
            eq(nodes.leaf_digest(p, a), nodes.leaf_digest(p, b)),
            eq(a, b),
        )
    });
    let node = forall(
        |(p, a, b, c, d): (u64, N::Digest, N::Digest, N::Digest, N::Digest)| {
            implies(
                eq(nodes.node_digest(p, &a, &b), nodes.node_digest(p, &c, &d)),
                and(eq(a, c), eq(b, d)),
            )
        },
    );

    and(leaf, node)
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
fn siblings<N: Nodes>(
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

/// Whether `elements` are the `2^height` leaves of a peak whose first leaf is at location
/// `start`, with every location of the peak representable.
fn fills(height: u32, start: u64, elements: &[Vec<u8>]) -> bool {
    height < 64
        && elements.len() as u64 == 1u64 << height
        && start <= u64::MAX - ((1u64 << height) - 1)
}

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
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

// Lean proves that these claims return true on every input when their `requires` holds.

/// **Completeness.** For the peak at `position` whose leaves at locations `start..` hold
/// `elements`, the honest opening of the leaf at `index` is accepted and yields the peak's
/// digest.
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
    if !fills(height, start, elements) || index >= elements.len() as u64 {
        return true;
    }
    let peak = subtree(nodes, position, height, elements, 0);
    let mut path = Vec::new();
    siblings(nodes, position, height, elements, 0, index, &mut path);
    match peak_digest(
        nodes,
        position,
        height,
        start,
        start + index,
        &elements[index as usize],
        &path,
    ) {
        Ok(digest) => digest == peak,
        Err(_) => false,
    }
}

/// **Soundness.** For the peak at `position` whose leaves at locations `start..` hold
/// `elements`, any opening of `element` at `location` that yields the peak's digest has
/// `location` inside the peak and `element` equal to the element stored there. The opening's
/// `path` is chosen by the adversary.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(
    hax,
    hax_lib::requires(hax_lib::prop::constructors::and(lawful(nodes), ideal(nodes)))
)]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
pub(crate) fn soundness<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    elements: &[Vec<u8>],
    location: u64,
    element: &[u8],
    path: &[N::Digest],
) -> bool
where
    N::Digest: PartialEq,
{
    if !fills(height, start, elements) {
        return true;
    }
    let peak = subtree(nodes, position, height, elements, 0);
    match peak_digest(nodes, position, height, start, location, element, path) {
        Err(_) => true,
        Ok(digest) => {
            if !(digest == peak) {
                return true;
            }
            start <= location
                && location - start < elements.len() as u64
                && bytes_eq(element, &elements[(location - start) as usize])
        }
    }
}

#[cfg(test)]
mod tests;
