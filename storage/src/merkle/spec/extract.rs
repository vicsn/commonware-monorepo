//! Searches for the collisions that the claims in [`super`] report.
//!
//! [`extract`] walks two openings of one peak and [`extract_root`] two single-element proofs,
//! and each returns where their computations first agree on different inputs. No review is
//! needed: a claim returns `true` only if `is_collision` accepts what they return, and Lean
//! proves that the claims return `true`.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::question_mark, clippy::manual_map)]

use super::{
    super::proof::element::{Nodes, fold_peaks, opened_peaks},
    Collision, bytes_eq, same,
};

/// One step of [`walk`]: the digests both openings give for a subtree, the indices of their
/// first unread siblings, and the lowest collision found on the way up.
type Walk<D> = (D, usize, D, usize, Option<Collision<D>>);

/// Whether two node inputs `(la, ra)` and `(lb, rb)` differ while their digests `da` and `db`
/// agree, all compared by bytes.
fn differs<D: AsRef<[u8]>>(da: &D, db: &D, la: &D, ra: &D, lb: &D, rb: &D) -> bool {
    same(da, db) && !(same(la, lb) && same(ra, rb))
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
    N::Digest: AsRef<[u8]>,
{
    if height == 0 {
        let da = nodes.leaf_digest(position, a);
        let db = nodes.leaf_digest(position, b);
        let found = if !bytes_eq(a, b) && same(&da, &db) {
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
    N::Digest: AsRef<[u8]>,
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
    N::Digest: AsRef<[u8]>,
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
    N::Digest: AsRef<[u8]>,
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
    N::Digest: AsRef<[u8]>,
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
    N::Digest: AsRef<[u8]>,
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
    if !(na == nb && ia == ib && same(&fa, &fb)) {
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

/// Given two single-element proofs, of `a` at `la` with `na` leaves, `ia` inactive peaks and
/// digests `da`, and of `b` at `lb` with `nb`, `ib` and `db`, that claim different leaf counts or
/// inactive peaks, returns the collision in the root's commitment to the size. The locations may
/// differ.
#[allow(clippy::too_many_arguments)]
pub(crate) fn extract_commit<N: Nodes>(
    nodes: &N,
    la: u64,
    a: &[u8],
    na: u64,
    ia: usize,
    da: &[N::Digest],
    lb: u64,
    b: &[u8],
    nb: u64,
    ib: usize,
    db: &[N::Digest],
) -> Option<Collision<N::Digest>> {
    let layout_a = match nodes.layout(na, ia, la) {
        Some(layout) => layout,
        None => return None,
    };
    let layout_b = match nodes.layout(nb, ib, lb) {
        Some(layout) => layout,
        None => return None,
    };
    let peaks_a = match opened_peaks(nodes, &layout_a, la, a, da) {
        Ok(peaks) => peaks,
        Err(_) => return None,
    };
    let peaks_b = match opened_peaks(nodes, &layout_b, lb, b, db) {
        Ok(peaks) => peaks,
        Err(_) => return None,
    };
    let fa = match fold_peaks(nodes, layout_a.to_fold, &peaks_a) {
        Some(folded) => folded,
        None => return None,
    };
    let fb = match fold_peaks(nodes, layout_b.to_fold, &peaks_b) {
        Some(folded) => folded,
        None => return None,
    };
    if na == nb && ia == ib {
        return None;
    }
    Some(Collision::Commit(na, ia, fa, nb, ib, fb))
}
