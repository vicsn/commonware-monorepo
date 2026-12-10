//! The terms the claims of [`super`] are stated in: strict order, what a collision is, which
//! leaves a claim selects and the layout of a lone peak. Byte equality comes from the shared hash model, [`crate::formal_hash`].
//! Lean checks every function of [`super`] as a claim, so these live in a module of their own.

use super::{super::super::proof::element::Layout, Nodes};
use crate::formal_hash::{bytes_eq, same};
use alloc::vec::Vec;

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
/// `a` and `b` that the searches in `extract.rs` were given.
#[derive(Clone, Copy)]
pub(crate) enum Collision<D> {
    /// `leaf_digest(p, a)` and `leaf_digest(p, b)` have the same bytes, with `a != b`.
    Leaf(u64),
    /// `node_digest(p, w, x)` and `node_digest(p, y, z)` have the same bytes, with `(w, x)` and
    /// `(y, z)` differing in bytes.
    Node(u64, D, D, D, D),
    /// `fold(w, x)` and `fold(y, z)` have the same bytes, with `(w, x)` and `(y, z)`
    /// differing in bytes.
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

/// The layout of a single-element proof in a structure whose only peak is the subtree at
/// `position` with `2^height` leaves from location `start`: the proof's digests are the siblings
/// on the path, and there are no other peaks to fold.
pub(crate) const fn one_peak(position: u64, height: u32, start: u64) -> Layout {
    Layout {
        before: 0,
        after: 0,
        position,
        height,
        start,
        to_fold: 0,
    }
}

/// Whether the `2^height` leaves of a peak whose first leaf is at location `start` are among
/// `elements`, the leaves of the structure indexed by location.
pub(crate) const fn fills(height: u32, start: u64, elements: &[Vec<u8>]) -> bool {
    let len = elements.len() as u64;
    height < 64 && start <= len && 1u64 << height <= len - start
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
