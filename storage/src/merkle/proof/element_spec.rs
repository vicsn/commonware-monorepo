//! Formal statements about single-element verification in [`super::element`].
//!
//! Each claim is a function that returns `true` on every input that satisfies its `requires`.
//! `verification/merkle` compiles this file and `element.rs` unchanged and extracts both to Lean,
//! where the contracts that hax generates from the `requires` and `ensures` attributes are
//! proved. The tests below run the same claims against production's geometries and SHA-256.
//!
//! - [`completeness`]: the honest opening of every leaf of every peak is accepted and yields
//!   the peak's digest.
//! - [`binding`]: two openings of different elements at the same location that yield the same
//!   peak digest give a hash collision, which [`extract`] finds and [`is_collision`] checks.
//! - [`root_binding`]: two single-element proofs of different elements at the same location
//!   that production's `root_digest` accepts with the same root give a hash collision, which
//!   [`extract_root`] finds, even if the proofs claim different leaf counts or inactive peaks.
//!
//! The only assumption is `lawful`; the hash is not assumed collision resistant. Both claims
//! hold for every geometry `Nodes::children`, so they cover every Merkle family. The code uses index loops and explicit
//! matches, which Aeneas translates without hand-written models.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

use super::element::{Error, Nodes, fold_peaks, opened_peaks, reconstruct, root_digest};
use alloc::vec::Vec;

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
const fn fills(height: u32, start: u64, elements: &[Vec<u8>]) -> bool {
    let len = elements.len() as u64;
    height < 64 && start <= len && 1u64 << height <= len - start
}

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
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

/// One step of [`walk`]: the digests both openings give for a subtree, the indices of their
/// first unread siblings, and the lowest collision found on the way up.
type Walk<D> = (D, usize, D, usize, Option<Collision<D>>);

/// Whether two node inputs `(la, ra)` and `(lb, rb)` differ while their digests `da` and `db`
/// agree.
fn differs<D: PartialEq>(da: &D, db: &D, la: &D, ra: &D, lb: &D, rb: &D) -> bool {
    *da == *db && !(*la == *lb && *ra == *rb)
}

/// `below` if a collision was found there, otherwise the collision at this node if `here`.
fn lowest<D>(
    below: Option<Collision<D>>,
    here: bool,
    collision: impl FnOnce() -> Collision<D>,
) -> Option<Collision<D>> {
    match below {
        Some(found) => Some(found),
        None => {
            if here {
                Some(collision())
            } else {
                None
            }
        }
    }
}

/// Rebuilds the subtree at `position` with `2^height` leaves from two openings of its leaf at
/// `offset`, as `reconstruct` does for each: `a` with the siblings `pa[ca..]` and `b` with
/// `pb[cb..]`. Returns `None` if an opening runs out of siblings. If `a != b`, the walk records
/// the lowest node or leaf where the two openings agree on the digest, which is a collision.
#[allow(clippy::too_many_arguments)]
fn walk<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    offset: u64,
    a: &[u8],
    pa: &[N::Digest],
    ca: usize,
    b: &[u8],
    pb: &[N::Digest],
    cb: usize,
) -> Option<Walk<N::Digest>>
where
    N::Digest: PartialEq,
{
    if height == 0 {
        let da = nodes.leaf_digest(position, a);
        let db = nodes.leaf_digest(position, b);
        let found = if !bytes_eq(a, b) && da == db {
            Some(Collision::Leaf(position))
        } else {
            None
        };
        return Some((da, ca, db, cb, found));
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    if offset < half {
        let (la, ca, lb, cb, found) =
            match walk(nodes, left, height - 1, offset, a, pa, ca, b, pb, cb) {
                Some(result) => result,
                None => return None,
            };
        if ca >= pa.len() || cb >= pb.len() {
            return None;
        }
        let ra = pa[ca];
        let rb = pb[cb];
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, ca + 1, db, cb + 1, found))
    } else {
        if ca >= pa.len() || cb >= pb.len() {
            return None;
        }
        let la = pa[ca];
        let lb = pb[cb];
        let (ra, ca, rb, cb, found) = match walk(
            nodes,
            right,
            height - 1,
            offset - half,
            a,
            pa,
            ca + 1,
            b,
            pb,
            cb + 1,
        ) {
            Some(result) => result,
            None => return None,
        };
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, ca, db, cb, found))
    }
}

/// Given two openings at `location` of the peak at `position` with `2^height` leaves from
/// location `start`, finds where their computations of the peak digest first agree on
/// different inputs.
#[allow(clippy::too_many_arguments)]
pub(crate) fn extract<N: Nodes>(
    nodes: &N,
    position: u64,
    height: u32,
    start: u64,
    location: u64,
    a: &[u8],
    pa: &[N::Digest],
    b: &[u8],
    pb: &[N::Digest],
) -> Option<Collision<N::Digest>>
where
    N::Digest: PartialEq,
{
    if height >= 64 || location < start || location - start >= 1u64 << height {
        return None;
    }
    match walk(
        nodes,
        position,
        height,
        location - start,
        a,
        pa,
        0,
        b,
        pb,
        0,
    ) {
        None => None,
        Some((_, _, _, _, found)) => found,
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

/// `first` if it holds a collision, otherwise `second`.
fn either<D>(first: Option<Collision<D>>, second: Option<Collision<D>>) -> Option<Collision<D>> {
    match first {
        Some(found) => Some(found),
        None => second,
    }
}

/// Folds `pa[i..end]` into `acc_a` and `pb[i..end]` into `acc_b` as `fold_from` does, and
/// records the first fold whose digests agree on different inputs.
type Folded<D> = (D, D, Option<Collision<D>>);

/// See [`Folded`]. Returns `None` if a list ends before `end`.
#[allow(clippy::too_many_arguments)]
fn walk_fold<N: Nodes>(
    nodes: &N,
    acc_a: N::Digest,
    acc_b: N::Digest,
    pa: &[N::Digest],
    pb: &[N::Digest],
    i: usize,
    end: usize,
) -> Option<Folded<N::Digest>>
where
    N::Digest: PartialEq,
{
    if i >= end {
        return Some((acc_a, acc_b, None));
    }
    if i >= pa.len() || i >= pb.len() {
        return None;
    }
    let next_a = nodes.fold(&acc_a, &pa[i]);
    let next_b = nodes.fold(&acc_b, &pb[i]);
    let here = if differs(&next_a, &next_b, &acc_a, &pa[i], &acc_b, &pb[i]) {
        Some(Collision::Fold(acc_a, pa[i], acc_b, pb[i]))
    } else {
        None
    };
    match walk_fold(nodes, next_a, next_b, pa, pb, i + 1, end) {
        None => None,
        Some((fa, fb, found)) => Some((fa, fb, either(here, found))),
    }
}

/// Bags `pa[i..]` and `pb[i..]`, which have equal and positive lengths, as `bag_back` does,
/// and records the lowest fold whose digests agree on different inputs.
fn walk_bag<N: Nodes>(nodes: &N, pa: &[N::Digest], pb: &[N::Digest], i: usize) -> Folded<N::Digest>
where
    N::Digest: PartialEq,
{
    if i + 1 >= pa.len() {
        return (pa[i], pb[i], None);
    }
    let (ra, rb, found) = walk_bag(nodes, pa, pb, i + 1);
    let da = nodes.fold(&pa[i], &ra);
    let db = nodes.fold(&pb[i], &rb);
    let here = if differs(&da, &db, &pa[i], &ra, &pb[i], &rb) {
        Some(Collision::Fold(pa[i], ra, pb[i], rb))
    } else {
        None
    };
    (da, db, either(found, here))
}

/// Folds the peak lists `pa` and `pb`, which have equal lengths, as `fold_peaks` does, and
/// records a fold whose digests agree on different inputs. Returns `None` if `fold_peaks`
/// would.
fn walk_peaks<N: Nodes>(
    nodes: &N,
    to_fold: usize,
    pa: &[N::Digest],
    pb: &[N::Digest],
) -> Option<Folded<N::Digest>>
where
    N::Digest: PartialEq,
{
    if pa.is_empty() || pa.len() != pb.len() {
        return None;
    }
    let prefix = if to_fold == 0 { 1 } else { to_fold };
    if prefix > pa.len() {
        return None;
    }
    if !nodes.backward() {
        return walk_fold(nodes, pa[0], pb[0], pa, pb, 1, pa.len());
    }
    let (aa, ab, prefix_found) = match walk_fold(nodes, pa[0], pb[0], pa, pb, 1, prefix) {
        Some(result) => result,
        None => return None,
    };
    if prefix >= pa.len() {
        return Some((aa, ab, prefix_found));
    }
    let (ba, bb, bag_found) = walk_bag(nodes, pa, pb, prefix);
    let da = nodes.fold(&aa, &ba);
    let db = nodes.fold(&ab, &bb);
    let here = if differs(&da, &db, &aa, &ba, &ab, &bb) {
        Some(Collision::Fold(aa, ba, ab, bb))
    } else {
        None
    };
    Some((da, db, either(prefix_found, either(bag_found, here))))
}

/// Given two single-element proofs at `location`, of `a` with `na` leaves, `ia` inactive peaks
/// and digests `da`, and of `b` with `nb`, `ib` and `db`, finds where their computations of the
/// root first agree on different inputs: the commitment to the leaf count, the folding of the
/// peaks, or the opened peak.
#[allow(clippy::too_many_arguments)]
pub(crate) fn extract_root<N: Nodes>(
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
) -> Option<Collision<N::Digest>>
where
    N::Digest: PartialEq,
{
    let la = match nodes.layout(na, ia, location) {
        Some(layout) => layout,
        None => return None,
    };
    let lb = match nodes.layout(nb, ib, location) {
        Some(layout) => layout,
        None => return None,
    };
    let peaks_a = match opened_peaks(nodes, &la, location, a, da) {
        Ok(peaks) => peaks,
        Err(_) => return None,
    };
    let peaks_b = match opened_peaks(nodes, &lb, location, b, db) {
        Ok(peaks) => peaks,
        Err(_) => return None,
    };
    let fa = match fold_peaks(nodes, la.to_fold, &peaks_a) {
        Some(folded) => folded,
        None => return None,
    };
    let fb = match fold_peaks(nodes, lb.to_fold, &peaks_b) {
        Some(folded) => folded,
        None => return None,
    };
    // Different leaf counts, inactive boundaries or folded peaks: the commitments collide.
    if !(na == nb && ia == ib && fa == fb) {
        return Some(Collision::Commit(na, ia, fa, nb, ib, fb));
    }
    // The same leaf count and boundary give the same layout, so the peak lists line up.
    match walk_peaks(nodes, la.to_fold, &peaks_a, &peaks_b) {
        None => None,
        Some((_, _, Some(collision))) => Some(collision),
        Some((_, _, None)) => {
            let cursor = la.before + la.after;
            match walk(
                nodes,
                la.position,
                la.height,
                location - la.start,
                a,
                da,
                cursor,
                b,
                db,
                cursor,
            ) {
                None => None,
                Some((_, _, _, _, found)) => found,
            }
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::{
        Bagging::{BackwardFold, ForwardFold},
        Family, Location,
        hasher::Standard,
        mem::Mem,
        mmb, mmr,
        proof::{FamilyNodes, element::Layout},
    };
    use commonware_cryptography::{Sha256, sha256};
    use commonware_utils::test_rng;
    use rand::RngExt as _;

    type D = sha256::Digest;
    type H = Standard<Sha256>;

    fn build<F: Family>(hasher: &H, elements: &[Vec<u8>]) -> Mem<F, D> {
        let mut mem = Mem::new();
        let batch = {
            let mut batch = mem.new_batch();
            for element in elements {
                batch = batch.add(hasher, element);
            }
            batch.merkleize(&mem, hasher)
        };
        mem.apply_batch(&batch).unwrap();
        mem
    }

    fn honest_path<N: Nodes>(
        nodes: &N,
        position: u64,
        height: u32,
        elements: &[Vec<u8>],
        start: u64,
        index: u64,
    ) -> Vec<N::Digest> {
        let mut path = Vec::new();
        siblings(nodes, position, height, elements, start, index, &mut path);
        path
    }

    /// The claims return `true` on every peak of production structures, for honest openings and
    /// for openings with an adversarial location, element and siblings.
    fn claims_hold<F: Family>() {
        let mut rng = test_rng();
        for bagging in [ForwardFold, BackwardFold] {
            let hasher = H::new(bagging);
            let nodes = FamilyNodes::<F, H>::new(&hasher);
            for n in 1u64..=40 {
                let elements: Vec<Vec<u8>> = (0..n).map(|i| i.to_be_bytes().to_vec()).collect();
                let mem = build::<F>(&hasher, &elements);
                let mut start = 0u64;
                for (position, height) in F::peaks(mem.size()) {
                    let width = 1u64 << height;
                    let digest = subtree(&nodes, *position, height, &elements, start);
                    assert_eq!(mem.get_node(position), Some(digest), "n={n}");
                    for index in 0..width {
                        assert!(completeness(
                            &nodes, *position, height, start, &elements, index
                        ));
                        let path = honest_path(&nodes, *position, height, &elements, start, index);
                        let location = start + index;
                        let stored = &elements[location as usize];
                        assert!(binding(
                            &nodes, *position, height, start, location, stored, &path, stored,
                            &path
                        ));

                        // An adversarial opening: other element, and tampered, shortened or
                        // extended siblings.
                        let honest = path.clone();
                        let element = if rng.random_bool(0.5) {
                            stored.clone()
                        } else {
                            rng.random::<u64>().to_be_bytes().to_vec()
                        };
                        let mut path = path;
                        match rng.random_range(0..4) {
                            0 if !path.is_empty() => {
                                let i = rng.random_range(0..path.len());
                                path[i].0[rng.random_range(0..32)] ^= 1;
                            }
                            1 => {
                                path.pop();
                            }
                            2 => path.push(digest),
                            _ => {}
                        }
                        assert!(binding(
                            &nodes, *position, height, start, location, stored, &honest, &element,
                            &path
                        ));
                    }
                    start += width;
                }
                assert_eq!(start, n);
            }
        }
    }

    /// A hash that ignores all but the first byte of an element, so different elements of a leaf
    /// can share a digest.
    struct Weak;

    impl Nodes for Weak {
        type Digest = u64;

        fn children(&self, position: u64, height: u32) -> (u64, u64) {
            (position - (1 << height), position - 1)
        }

        fn leaf_digest(&self, position: u64, element: &[u8]) -> u64 {
            position.wrapping_mul(31) ^ u64::from(element.first().copied().unwrap_or(0))
        }

        fn node_digest(&self, position: u64, left: &u64, right: &u64) -> u64 {
            position
                .wrapping_mul(0x9e37_79b9)
                .wrapping_add(left.wrapping_mul(1_000_003))
                .wrapping_add(*right)
        }

        fn layout(&self, _: u64, inactive: usize, _: u64) -> Option<Layout> {
            (inactive == 0).then_some(Layout {
                before: 0,
                after: 0,
                position: 14,
                height: 3,
                start: 0,
                to_fold: 0,
            })
        }

        fn fold(&self, acc: &u64, peak: &u64) -> u64 {
            acc.wrapping_mul(7).wrapping_add(*peak)
        }

        fn commit(&self, _: u64, _: usize, folded: &u64) -> u64 {
            folded.wrapping_mul(3)
        }

        fn backward(&self) -> bool {
            false
        }
    }

    #[test]
    fn binding_finds_collisions_of_a_weak_hash() {
        let elements: Vec<Vec<u8>> = (0..8u8).map(|i| vec![i, 0]).collect();
        let (position, height) = (14, 3);
        for index in 0..8u64 {
            let path = honest_path(&Weak, position, height, &elements, 0, index);
            let stored = &elements[index as usize];
            let forged = [stored[0], 1];
            assert_eq!(
                peak_digest(&Weak, position, height, 0, index, &forged, &path),
                peak_digest(&Weak, position, height, 0, index, stored, &path)
            );
            let collision = extract(
                &Weak, position, height, 0, index, stored, &path, &forged, &path,
            )
            .unwrap();
            assert!(matches!(collision, Collision::Leaf(_)));
            assert!(is_collision(&Weak, stored, &forged, collision));
            assert!(binding(
                &Weak, position, height, 0, index, stored, &path, &forged, &path
            ));
        }
    }

    #[test]
    fn root_binding_finds_collisions_of_a_weak_hash() {
        let elements: Vec<Vec<u8>> = (0..8u8).map(|i| vec![i, 0]).collect();
        for index in 0..8u64 {
            let path = honest_path(&Weak, 14, 3, &elements, 0, index);
            let stored = &elements[index as usize];
            let forged = [stored[0], 1];
            // Same claimed size: the leaves collide.
            let collision =
                extract_root(&Weak, index, stored, 8, 0, &path, &forged, 8, 0, &path).unwrap();
            assert!(matches!(collision, Collision::Leaf(_)));
            assert!(is_collision(&Weak, stored, &forged, collision));
            // Different claimed sizes: the commitments collide.
            assert_eq!(
                root_digest(&Weak, 8, 0, index, stored, &path),
                root_digest(&Weak, 9, 0, index, &forged, &path)
            );
            let collision =
                extract_root(&Weak, index, stored, 8, 0, &path, &forged, 9, 0, &path).unwrap();
            assert!(matches!(collision, Collision::Commit(8, 0, _, 9, 0, _)));
            assert!(is_collision(&Weak, stored, &forged, collision));
            assert!(root_binding(
                &Weak, index, stored, 8, 0, &path, &forged, 9, 0, &path
            ));
        }
    }

    /// The single-element path through `root_digest` reports what the general range
    /// reconstruction reports, for honest and tampered proofs, and `root_binding` holds for
    /// every honest proof against forged elements and tampered proofs.
    fn root_path_matches_range_path<F: Family>() {
        let mut rng = test_rng();
        for bagging in [ForwardFold, BackwardFold] {
            let hasher = H::new(bagging);
            let nodes = FamilyNodes::<F, H>::new(&hasher);
            for n in 1u64..=24 {
                let elements: Vec<Vec<u8>> = (0..n).map(|i| i.to_be_bytes().to_vec()).collect();
                let mem = build::<F>(&hasher, &elements);
                let peaks = F::peaks(mem.size()).count();
                for inactive in 0..=peaks {
                    for location in 0..n {
                        let loc = Location::<F>::new(location);
                        let honest = mem.proof(&hasher, loc, inactive).unwrap();
                        let stored = &elements[location as usize];
                        let mut proofs = vec![honest.clone()];
                        for _ in 0..4 {
                            let mut tampered = honest.clone();
                            match rng.random_range(0..5) {
                                0 if !tampered.digests.is_empty() => {
                                    let i = rng.random_range(0..tampered.digests.len());
                                    tampered.digests[i].0[rng.random_range(0..32)] ^= 1;
                                }
                                1 => {
                                    tampered.digests.pop();
                                }
                                2 => tampered.digests.push(D::from([7; 32])),
                                3 => {
                                    tampered.leaves =
                                        Location::new(*tampered.leaves + rng.random_range(1..4));
                                }
                                _ => {
                                    tampered.inactive_peaks = rng.random_range(0..=peaks + 1);
                                }
                            }
                            proofs.push(tampered);
                        }
                        for proof in &proofs {
                            for element in [stored.clone(), b"forged".to_vec()] {
                                let single = proof.reconstruct_root(&hasher, loc, [&element]);
                                let mut collected = Vec::new();
                                let range = proof.reconstruct_root_inner(
                                    &hasher,
                                    loc,
                                    [&element],
                                    Some(&mut collected),
                                );
                                assert_eq!(
                                    format!("{single:?}"),
                                    format!("{range:?}"),
                                    "n={n} inactive={inactive} location={location}"
                                );
                                assert!(root_binding(
                                    &nodes,
                                    location,
                                    stored,
                                    *honest.leaves,
                                    honest.inactive_peaks,
                                    &honest.digests,
                                    &element,
                                    *proof.leaves,
                                    proof.inactive_peaks,
                                    &proof.digests,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn mmr_root_path_matches_range_path() {
        root_path_matches_range_path::<mmr::Family>();
    }

    #[test]
    fn mmb_root_path_matches_range_path() {
        root_path_matches_range_path::<mmb::Family>();
    }

    #[test]
    fn mmr_claims_hold() {
        claims_hold::<mmr::Family>();
    }

    #[test]
    fn mmb_claims_hold() {
        claims_hold::<mmb::Family>();
    }

    /// In an MMR with one peak, production's proof is the spec's honest opening, and production
    /// accepts a tampered opening exactly when `peak_digest` yields the peak.
    #[test]
    fn single_peak_mmr_proofs_are_spec_openings() {
        let hasher = H::new(ForwardFold);
        let nodes = FamilyNodes::<mmr::Family, H>::new(&hasher);
        for height in 0..=6u32 {
            let elements: Vec<Vec<u8>> = (0..1u64 << height)
                .map(|i| i.to_be_bytes().to_vec())
                .collect();
            let mem = build::<mmr::Family>(&hasher, &elements);
            let root = mem.root(&hasher, 0).unwrap();
            let position = *mem.size() - 1;
            let peak = subtree(&nodes, position, height, &elements, 0);
            for index in 0..elements.len() as u64 {
                let proof = mem.proof(&hasher, Location::new(index), 0).unwrap();
                assert_eq!(
                    proof.digests,
                    honest_path(&nodes, position, height, &elements, 0, index)
                );
                let accepts = |location: u64, element: &[u8], digests: &[D]| {
                    let mut tampered = proof.clone();
                    tampered.digests = digests.to_vec();
                    let production = tampered.verify_element_inclusion(
                        &hasher,
                        Location::new(location),
                        element,
                        &root,
                    );
                    let spec = peak_digest(&nodes, position, height, 0, location, element, digests)
                        == Ok(peak);
                    assert_eq!(production, spec);
                    production
                };
                let element = &elements[index as usize];
                assert!(accepts(index, element, &proof.digests));
                assert!(!accepts(index, b"other", &proof.digests));
                let other = (index + 1) % elements.len() as u64;
                assert_eq!(accepts(other, element, &proof.digests), other == index);
                let mut longer = proof.digests.clone();
                longer.push(peak);
                assert!(!accepts(index, element, &longer));
                if !proof.digests.is_empty() {
                    assert!(!accepts(index, element, &proof.digests[1..]));
                }
                for i in 0..proof.digests.len() {
                    let mut swapped = proof.digests.clone();
                    swapped[i] = peak;
                    assert!(!accepts(index, element, &swapped));
                }
            }
        }
    }
}
