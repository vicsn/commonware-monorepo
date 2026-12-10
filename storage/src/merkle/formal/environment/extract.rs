//! Searches for the collisions that the claims in [`super::super::claims`] report.
//!
//! [`extract`] walks two openings of one peak, [`extract_root`] two single-element proofs,
//! [`extract_range`] two range proofs and [`extract_multi`] two multi-proofs, and each returns
//! where their computations first agree on different inputs. Where the two computations take
//! the same steps, production's own code runs both at once over [`Pair`], whose hash operations
//! record the collision. No review is needed: a claim returns
//! `true` only if `is_collision` accepts what they return, and Lean proves that the claims return
//! `true`.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::manual_map,
    clippy::len_zero
)]

use super::super::{
    super::proof::{
        element::{
            Layout, Nodes, Peak, fold_peaks, opened_peaks, reconstruct, root_digest, root_folded,
        },
        multi::{Multi, child, digests_equal, multi_list, split, witness},
        range::{Inputs, Listed, range_list, rebuild, rebuild_peaks},
    },
    claims::terms::Collision,
};
use crate::formal_hash::{bytes_eq, same};
use alloc::vec::Vec;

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

/// The lowest collision found among the hash operations of two computations, if any.
#[derive(Clone, Copy)]
pub(crate) enum Found<D> {
    /// No operation so far agreed on the digest of different inputs.
    Nothing,
    /// The lowest operation that did.
    Collision(Collision<D>),
}

/// The digests that two computations give for one node, and the lowest collision found below
/// it: two different inputs that one hash operation of the two computations maps to the same
/// digest.
#[derive(Clone, Copy)]
pub(crate) struct Both<D> {
    /// The digest of the first computation.
    pub(crate) a: D,
    /// The digest of the second computation.
    pub(crate) b: D,
    /// The lowest collision among the hash operations that made the digests.
    pub(crate) found: Found<D>,
}

/// Runs two computations over `nodes` in lockstep: every hash operation is `nodes`' own on each
/// side, and records a collision if the two sides agree on the digest but not on the inputs, so
/// production's code over `Pair` walks two proofs at once. The first computation hashes the
/// element it is given and the second hashes `b`.
pub(crate) struct Pair<'a, N> {
    /// The structure's nodes.
    pub(crate) nodes: &'a N,
    /// The element of the second computation.
    pub(crate) b: &'a [u8],
}

/// `first` if it holds a collision, otherwise `second`.
const fn either<D: Copy>(first: Found<D>, second: Found<D>) -> Found<D> {
    match first {
        Found::Collision(_) => first,
        Found::Nothing => second,
    }
}

/// The collision that `found` holds, if any.
const fn collision<D: Copy>(found: Found<D>) -> Option<Collision<D>> {
    match found {
        Found::Collision(collision) => Some(collision),
        Found::Nothing => None,
    }
}

impl<N: Nodes> Nodes for Pair<'_, N>
where
    N::Digest: AsRef<[u8]>,
{
    type Digest = Both<N::Digest>;

    fn children(&self, position: u64, height: u32) -> (u64, u64) {
        self.nodes.children(position, height)
    }

    fn leaf_digest(&self, position: u64, element: &[u8]) -> Self::Digest {
        let a = self.nodes.leaf_digest(position, element);
        let b = self.nodes.leaf_digest(position, self.b);
        let found = if !bytes_eq(element, self.b) && same(&a, &b) {
            Found::Collision(Collision::Leaf(position))
        } else {
            Found::Nothing
        };
        Both { a, b, found }
    }

    fn node_digest(
        &self,
        position: u64,
        left: &Self::Digest,
        right: &Self::Digest,
    ) -> Self::Digest {
        let a = self.nodes.node_digest(position, &left.a, &right.a);
        let b = self.nodes.node_digest(position, &left.b, &right.b);
        let here = if differs(&a, &b, &left.a, &right.a, &left.b, &right.b) {
            Found::Collision(Collision::Node(position, left.a, right.a, left.b, right.b))
        } else {
            Found::Nothing
        };
        let found = either(left.found, either(right.found, here));
        Both { a, b, found }
    }

    fn layout(&self, leaves: u64, inactive: usize, location: u64) -> Option<Layout> {
        self.nodes.layout(leaves, inactive, location)
    }

    fn fold(&self, acc: &Self::Digest, peak: &Self::Digest) -> Self::Digest {
        let a = self.nodes.fold(&acc.a, &peak.a);
        let b = self.nodes.fold(&acc.b, &peak.b);
        let here = if differs(&a, &b, &acc.a, &peak.a, &acc.b, &peak.b) {
            Found::Collision(Collision::Fold(acc.a, peak.a, acc.b, peak.b))
        } else {
            Found::Nothing
        };
        let found = either(acc.found, either(peak.found, here));
        Both { a, b, found }
    }

    fn commit(&self, leaves: u64, inactive: usize, folded: &Self::Digest) -> Self::Digest {
        let a = self.nodes.commit(leaves, inactive, &folded.a);
        let b = self.nodes.commit(leaves, inactive, &folded.b);
        let here = if same(&a, &b) && !same(&folded.a, &folded.b) {
            Found::Collision(Collision::Commit(
                leaves, inactive, folded.a, leaves, inactive, folded.b,
            ))
        } else {
            Found::Nothing
        };
        let found = either(folded.found, here);
        Both { a, b, found }
    }

    fn backward(&self) -> bool {
        self.nodes.backward()
    }

    fn peaks(&self, leaves: u64) -> Option<Vec<Peak>> {
        self.nodes.peaks(leaves)
    }
}

/// The digests `pa` and `pb` side by side, with no collision found, or `None` if the lists
/// differ in length.
fn both<D: Copy>(pa: &[D], pb: &[D]) -> Option<Vec<Both<D>>> {
    if pa.len() != pb.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < pa.len() {
        out.push(Both {
            a: pa[i],
            b: pb[i],
            found: Found::Nothing,
        });
        i += 1;
    }
    Some(out)
}

/// Given two openings at `location` of the peak at `position` with `2^height` leaves from
/// location `start`, finds where their computations of the peak digest first agree on
/// different inputs: production's `reconstruct` rebuilds both at once over [`Pair`].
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
    let siblings = match both(pa, pb) {
        Some(siblings) => siblings,
        None => return None,
    };
    match reconstruct(
        &Pair { nodes, b },
        position,
        height,
        location - start,
        a,
        &siblings,
        0,
    ) {
        None => None,
        Some((peak, _)) => collision(peak.found),
    }
}

/// Folds the peak lists `pa` and `pb` at once, as production's `fold_peaks` folds each, and
/// returns a fold whose digests agree on different inputs, if there is one. Returns `None` if
/// the lists differ in length or `fold_peaks` rejects them.
fn fold_both<N: Nodes>(
    nodes: &N,
    to_fold: usize,
    pa: &[N::Digest],
    pb: &[N::Digest],
) -> Option<Option<Collision<N::Digest>>>
where
    N::Digest: AsRef<[u8]>,
{
    let peaks = match both(pa, pb) {
        Some(peaks) => peaks,
        None => return None,
    };
    match fold_peaks(&Pair { nodes, b: &[] }, to_fold, &peaks) {
        None => None,
        Some(folded) => Some(collision(folded.found)),
    }
}

/// Given two single-element proofs at `location`, of `a` with `na` leaves, `ia` inactive peaks
/// and digests `da`, and of `b` with `nb`, `ib` and `db`, finds where their computations of the
/// root first agree on different inputs. If the sizes differ, that is the commitment to the
/// size. Otherwise the layouts are the same, and production's `root_digest` computes both roots
/// at once over [`Pair`].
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
    if !(na == nb && ia == ib) {
        let fa = match root_folded(nodes, na, ia, location, a, da) {
            Ok(folded) => folded,
            Err(_) => return None,
        };
        let fb = match root_folded(nodes, nb, ib, location, b, db) {
            Ok(folded) => folded,
            Err(_) => return None,
        };
        return Some(Collision::Commit(na, ia, fa, nb, ib, fb));
    }
    let digests = match both(da, db) {
        Some(digests) => digests,
        None => return None,
    };
    match root_digest(&Pair { nodes, b }, na, ia, location, a, &digests) {
        Ok(root) => collision(root.found),
        Err(_) => None,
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

/// One step of [`walk_range`]: the digests both proofs give for a subtree, the indices of their
/// first unread siblings, and the lowest collision found on the way up.
type RangeWalk<D> = (D, usize, D, usize, Option<Collision<D>>);

/// Rebuilds, as `rebuild` does for each, the subtree at `position` with `2^height` leaves, the
/// first at location `first`, from two range proofs whose ranges both hold `location`, a leaf of
/// the subtree: `a` from its siblings at `cursor_a` onward, and `b` likewise. Returns `None` if a
/// proof is rejected. If the elements the two proofs give for `location` differ, the walk
/// records the lowest node or leaf on the path to `location` where they agree on the digest,
/// which is a collision.
#[allow(clippy::too_many_arguments)]
fn walk_range<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    position: u64,
    height: u32,
    first: u64,
    location: u64,
    a: &Inputs<'_, E, N::Digest>,
    cursor_a: usize,
    b: &Inputs<'_, E, N::Digest>,
    cursor_b: usize,
) -> Option<RangeWalk<N::Digest>>
where
    N::Digest: AsRef<[u8]>,
{
    if height >= 64 {
        return None;
    }
    if height == 0 {
        if location < a.start
            || location - a.start >= a.elements.len() as u64
            || location < b.start
            || location - b.start >= b.elements.len() as u64
        {
            return None;
        }
        let ea = a.elements[(location - a.start) as usize].as_ref();
        let eb = b.elements[(location - b.start) as usize].as_ref();
        let da = nodes.leaf_digest(position, ea);
        let db = nodes.leaf_digest(position, eb);
        let found = if !bytes_eq(ea, eb) && same(&da, &db) {
            Some(Collision::Leaf(position))
        } else {
            None
        };
        return Some((da, cursor_a, db, cursor_b, found));
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    if half > u64::MAX - first {
        return None;
    }
    let mut unused = Vec::new();
    if location < first || location - first < half {
        let (la, cursor_a, lb, cursor_b, found) = match walk_range(
            nodes,
            left,
            height - 1,
            first,
            location,
            a,
            cursor_a,
            b,
            cursor_b,
        ) {
            Some(result) => result,
            None => return None,
        };
        let (ra, cursor_a) = match rebuild(
            nodes,
            right,
            height - 1,
            first + half,
            a,
            cursor_a,
            false,
            &mut unused,
        ) {
            Ok(result) => result,
            Err(_) => return None,
        };
        let (rb, cursor_b) = match rebuild(
            nodes,
            right,
            height - 1,
            first + half,
            b,
            cursor_b,
            false,
            &mut unused,
        ) {
            Ok(result) => result,
            Err(_) => return None,
        };
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, cursor_a, db, cursor_b, found))
    } else {
        let (la, cursor_a) = match rebuild(
            nodes,
            left,
            height - 1,
            first,
            a,
            cursor_a,
            false,
            &mut unused,
        ) {
            Ok(result) => result,
            Err(_) => return None,
        };
        let (lb, cursor_b) = match rebuild(
            nodes,
            left,
            height - 1,
            first,
            b,
            cursor_b,
            false,
            &mut unused,
        ) {
            Ok(result) => result,
            Err(_) => return None,
        };
        let (ra, cursor_a, rb, cursor_b, found) = match walk_range(
            nodes,
            right,
            height - 1,
            first + half,
            location,
            a,
            cursor_a,
            b,
            cursor_b,
        ) {
            Some(result) => result,
            None => return None,
        };
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, cursor_a, db, cursor_b, found))
    }
}

/// The peak list of a range proof cut to fold its first `cut` peaks into the leading
/// accumulator and to bag the peaks from `tail` onward into the trailing one, as its own fold
/// does: `cut` is at least the peaks its leading accumulator stands for and at most `first`,
/// and `tail` is at least `last` and at most where its trailing accumulator starts. Returns
/// `None` if the list is too short for the cut.
fn recut<N: Nodes>(
    nodes: &N,
    listed: &Listed<N::Digest>,
    cut: usize,
    tail: usize,
) -> Option<Vec<N::Digest>> {
    // Entry `g - offset` of the list holds peak `g` for the peaks listed or rebuilt.
    let offset = if listed.folded > 0 {
        listed.folded - 1
    } else {
        0
    };
    let list = &listed.list;
    if list.len() == 0 || cut < offset || tail < offset || tail - offset > list.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    if cut > 0 {
        if cut - offset > list.len() {
            return None;
        }
        let mut acc = list[0];
        let mut j = 1;
        while j < cut - offset {
            acc = nodes.fold(&acc, &list[j]);
            j += 1;
        }
        out.push(acc);
        i = cut - offset;
    }
    while i < tail - offset {
        out.push(list[i]);
        i += 1;
    }
    if tail - offset < list.len() {
        out.push(bag_tail(nodes, list, tail - offset));
    }
    Some(out)
}

/// Bags `list[i..]`, which is not empty, from the newest to the oldest, as `fold_peaks` does.
fn bag_tail<N: Nodes>(nodes: &N, list: &[N::Digest], i: usize) -> N::Digest {
    if i + 1 >= list.len() {
        return list[i];
    }
    let rest = bag_tail(nodes, list, i + 1);
    nodes.fold(&list[i], &rest)
}

/// The number of entries to fold oldest first in a peak list whose leading accumulator stands
/// for `cut` peaks, for a proof that commits `inactive` peaks as inactive, as `range_list`
/// computes it.
const fn fold_count(cut: usize, inactive: usize) -> usize {
    if cut == 0 {
        inactive
    } else if inactive > cut {
        inactive - cut + 1
    } else {
        1
    }
}

/// Given two range proofs whose ranges both hold `location`, of the elements `ea` from `sa`
/// with `na` leaves, `ia` inactive peaks and digests `da`, and of `eb` from `sb` with `nb`, `ib`
/// and `db`, finds where their computations of the root first agree on different inputs: the
/// commitment to the size, the folding of the peaks, or the peak that holds `location`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn extract_range<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    location: u64,
    na: u64,
    ia: usize,
    sa: u64,
    ea: &[E],
    da: &[N::Digest],
    nb: u64,
    ib: usize,
    sb: u64,
    eb: &[E],
    db: &[N::Digest],
) -> Option<Collision<N::Digest>>
where
    N::Digest: AsRef<[u8]>,
{
    let mut unused = Vec::new();
    let la = match range_list(
        nodes,
        na,
        ia,
        sa,
        ea.len() as u64,
        ea,
        da,
        false,
        &mut unused,
    ) {
        Ok(listed) => listed,
        Err(_) => return None,
    };
    let lb = match range_list(
        nodes,
        nb,
        ib,
        sb,
        eb.len() as u64,
        eb,
        db,
        false,
        &mut unused,
    ) {
        Ok(listed) => listed,
        Err(_) => return None,
    };
    let fa = match fold_peaks(nodes, la.to_fold, &la.list) {
        Some(folded) => folded,
        None => return None,
    };
    let fb = match fold_peaks(nodes, lb.to_fold, &lb.list) {
        Some(folded) => folded,
        None => return None,
    };
    // Different sizes or folds: the commitments collide.
    if !(na == nb && ia == ib && same(&fa, &fb)) {
        return Some(Collision::Commit(na, ia, fa, nb, ib, fb));
    }
    // The same size gives the same peaks. Cut both lists alike, then compare them.
    let cut = if la.folded > lb.folded {
        la.folded
    } else {
        lb.folded
    };
    let tail = if la.tail < lb.tail { la.tail } else { lb.tail };
    let pa = match recut(nodes, &la, cut, tail) {
        Some(list) => list,
        None => return None,
    };
    let pb = match recut(nodes, &lb, cut, tail) {
        Some(list) => list,
        None => return None,
    };
    match fold_both(nodes, fold_count(cut, ia), &pa, &pb) {
        None => return None,
        Some(Some(collision)) => return Some(collision),
        Some(None) => {}
    }
    // The peak lists agree, so the peak that holds `location` does: walk into it.
    let peaks = match nodes.peaks(na) {
        Some(peaks) => peaks,
        None => return None,
    };
    let mut k = 0;
    while k < peaks.len()
        && !(peaks[k].height < 64
            && peaks[k].start <= location
            && location - peaks[k].start < 1u64 << peaks[k].height)
    {
        k += 1;
    }
    if k >= peaks.len() || k < la.first || k < lb.first {
        return None;
    }
    if ea.len() as u64 > u64::MAX - sa || eb.len() as u64 > u64::MAX - sb {
        return None;
    }
    let inputs_a = Inputs {
        start: sa,
        end: sa + ea.len() as u64,
        elements: ea,
        siblings: &da[la.head..],
    };
    let inputs_b = Inputs {
        start: sb,
        end: sb + eb.len() as u64,
        elements: eb,
        siblings: &db[lb.head..],
    };
    let mut list = Vec::new();
    let cursor_a = match rebuild_peaks(
        nodes,
        &peaks,
        la.first,
        k,
        &inputs_a,
        0,
        false,
        &mut unused,
        &mut list,
    ) {
        Ok(cursor) => cursor,
        Err(_) => return None,
    };
    let cursor_b = match rebuild_peaks(
        nodes,
        &peaks,
        lb.first,
        k,
        &inputs_b,
        0,
        false,
        &mut unused,
        &mut list,
    ) {
        Ok(cursor) => cursor,
        Err(_) => return None,
    };
    match walk_range(
        nodes,
        peaks[k].position,
        peaks[k].height,
        peaks[k].start,
        location,
        &inputs_a,
        cursor_a,
        &inputs_b,
        cursor_b,
    ) {
        None => None,
        Some((_, _, _, _, found)) => found,
    }
}

/// One step of [`walk_multi`]: the digests both multi-proofs give for a subtree, and the lowest
/// collision found on the way up.
type MultiWalk<D> = (D, D, Option<Collision<D>>);

/// Whether a subtree's rebuilt `digest` passes the check that `child` makes when its sibling
/// also holds selected elements: the proof lists the subtree's digest, and it is equal.
fn listed_equal<E, D: Copy + AsRef<[u8]>>(
    inputs: &Multi<'_, E, D>,
    position: u64,
    digest: &D,
    sibling_selected: bool,
) -> bool {
    if !sibling_selected {
        return true;
    }
    match witness(inputs, position) {
        Some(listed) => digests_equal(&listed, digest),
        None => false,
    }
}

/// Rebuilds the subtree at `position` with `2^height` leaves, the first at location `first`, from
/// two multi-proofs, as `rebuild_multi` does for each: `a` from its selected elements
/// `alo..ahi` and `b` from `blo..bhi`, which both hold `location`. Returns `None` if a proof is
/// rejected. The walk records the lowest node or leaf where the two proofs agree on the digest
/// but not on the inputs, which is a collision.
#[allow(clippy::too_many_arguments)]
fn walk_multi<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    position: u64,
    height: u32,
    first: u64,
    location: u64,
    a: &Multi<'_, E, N::Digest>,
    alo: usize,
    ahi: usize,
    b: &Multi<'_, E, N::Digest>,
    blo: usize,
    bhi: usize,
) -> Option<MultiWalk<N::Digest>>
where
    N::Digest: AsRef<[u8]>,
{
    if height >= 64 || alo >= ahi || ahi > a.elements.len() || blo >= bhi || bhi > b.elements.len()
    {
        return None;
    }
    if height == 0 {
        if ahi - alo != 1 || bhi - blo != 1 {
            return None;
        }
        let ea = a.elements[alo].as_ref();
        let eb = b.elements[blo].as_ref();
        let da = nodes.leaf_digest(position, ea);
        let db = nodes.leaf_digest(position, eb);
        let found = if !bytes_eq(ea, eb) && same(&da, &db) {
            Some(Collision::Leaf(position))
        } else {
            None
        };
        return Some((da, db, found));
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    if half > u64::MAX - first {
        return None;
    }
    let amid = split(a.locations, alo, ahi, first + half);
    let bmid = split(b.locations, blo, bhi, first + half);
    if location < first || location - first < half {
        let (la, lb, found) = match walk_multi(
            nodes,
            left,
            height - 1,
            first,
            location,
            a,
            alo,
            amid,
            b,
            blo,
            bmid,
        ) {
            Some(result) => result,
            None => return None,
        };
        if !listed_equal(a, left, &la, amid < ahi) || !listed_equal(b, left, &lb, bmid < bhi) {
            return None;
        }
        let ra = match child(
            nodes,
            right,
            height - 1,
            first + half,
            a,
            amid,
            ahi,
            alo < amid,
        ) {
            Some(digest) => digest,
            None => return None,
        };
        let rb = match child(
            nodes,
            right,
            height - 1,
            first + half,
            b,
            bmid,
            bhi,
            blo < bmid,
        ) {
            Some(digest) => digest,
            None => return None,
        };
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, db, found))
    } else {
        let la = match child(nodes, left, height - 1, first, a, alo, amid, amid < ahi) {
            Some(digest) => digest,
            None => return None,
        };
        let lb = match child(nodes, left, height - 1, first, b, blo, bmid, bmid < bhi) {
            Some(digest) => digest,
            None => return None,
        };
        let (ra, rb, found) = match walk_multi(
            nodes,
            right,
            height - 1,
            first + half,
            location,
            a,
            amid,
            ahi,
            b,
            bmid,
            bhi,
        ) {
            Some(result) => result,
            None => return None,
        };
        if !listed_equal(a, right, &ra, alo < amid) || !listed_equal(b, right, &rb, blo < bmid) {
            return None;
        }
        let da = nodes.node_digest(position, &la, &ra);
        let db = nodes.node_digest(position, &lb, &rb);
        let found = lowest(found, differs(&da, &db, &la, &ra, &lb, &rb), || {
            Collision::Node(position, la, ra, lb, rb)
        });
        Some((da, db, found))
    }
}

/// The index of the first peak from `k` on that holds `location`, or `peaks.len()` if there is
/// none.
fn holding_peak(peaks: &[Peak], location: u64, k: usize) -> usize {
    if k >= peaks.len() {
        return k;
    }
    let peak = &peaks[k];
    if peak.height < 64 && peak.start <= location && location - peak.start < 1u64 << peak.height {
        return k;
    }
    holding_peak(peaks, location, k + 1)
}

/// Searches two multi-proofs that both select `location`, `a` in a structure with `na` leaves
/// and `ia` inactive peaks and `b` with `nb` and `ib`, for where they first agree on different
/// inputs.
#[allow(clippy::too_many_arguments)]
pub(crate) fn extract_multi<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    location: u64,
    na: u64,
    ia: usize,
    a: &Multi<'_, E, N::Digest>,
    nb: u64,
    ib: usize,
    b: &Multi<'_, E, N::Digest>,
) -> Option<Collision<N::Digest>>
where
    N::Digest: AsRef<[u8]>,
{
    let la = match multi_list(nodes, na, a) {
        Some(list) => list,
        None => return None,
    };
    let lb = match multi_list(nodes, nb, b) {
        Some(list) => list,
        None => return None,
    };
    let fa = match fold_peaks(nodes, ia, &la) {
        Some(folded) => folded,
        None => return None,
    };
    let fb = match fold_peaks(nodes, ib, &lb) {
        Some(folded) => folded,
        None => return None,
    };
    // Different sizes or folds: the commitments collide.
    if !(na == nb && ia == ib && same(&fa, &fb)) {
        return Some(Collision::Commit(na, ia, fa, nb, ib, fb));
    }
    // The same size gives the same peaks, one entry each: compare the lists.
    match fold_both(nodes, ia, &la, &lb) {
        None => return None,
        Some(Some(collision)) => return Some(collision),
        Some(None) => {}
    }
    // The peak lists agree, so the peak that holds `location` does: walk into it.
    let peaks = match nodes.peaks(na) {
        Some(peaks) => peaks,
        None => return None,
    };
    let k = holding_peak(&peaks, location, 0);
    if k >= peaks.len() {
        return None;
    }
    let peak = &peaks[k];
    let end = peak.start + (1u64 << peak.height);
    let alo = split(a.locations, 0, a.locations.len(), peak.start);
    let ahi = split(a.locations, 0, a.locations.len(), end);
    let blo = split(b.locations, 0, b.locations.len(), peak.start);
    let bhi = split(b.locations, 0, b.locations.len(), end);
    match walk_multi(
        nodes,
        peak.position,
        peak.height,
        peak.start,
        location,
        a,
        alo,
        ahi,
        b,
        blo,
        bhi,
    ) {
        None => None,
        Some((_, _, found)) => found,
    }
}
