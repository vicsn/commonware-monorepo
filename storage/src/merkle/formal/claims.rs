//! The claims about Merkle verification. Every function here returns `true` on every input, for
//! every [`Nodes`] whose operations return; Lean proves it for each function of this module, and
//! fails if one is missing. Each claim takes its environment, the [`Nodes`], and one input of
//! [`inputs`], which holds everything else it quantifies over.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::{
    super::proof::{
        element::{Error, Nodes, opened_peaks, root_digest},
        multi::{Multi, multi_root},
        range::{Inputs, range_root, rebuild},
    },
    environment::{
        extract::{extract, extract_multi, extract_range, extract_root},
        model::{siblings, sort_nodes},
    },
};
use crate::formal_hash::{bytes_eq, same};
use alloc::vec::Vec;
use terms::{descends, fills, is_collision, one_peak, selects};

/// **An honest opening is accepted with the peak's digest.** (Safety and liveness.) For a structure
/// whose leaf at each location `i` holds `input.elements[i]`, and its peak `input.peak`, at
/// `position` with `2^height` leaves from location `start`, the honest opening of the peak's leaf
/// at `input.index` is accepted by production's `opened_peaks`, as the opening of a structure
/// whose only peak it is, and yields the peak's digest. The honest digests are those that
/// production's `rebuild` of `range.rs` gives from all the elements and no sibling: the peak's
/// digest is its result for the peak, and the honest opening holds its result for each subtree
/// off the path. So the claim says that `rebuild` gives each of them and that `reconstruct`
/// agrees with `rebuild` on honest data. Without it, a `reconstruct` that rejects every opening
/// would satisfy every binding claim. The hypothesis holds for every peak of an honest structure,
/// and the claim pins the digest, not only acceptance: a `reconstruct` that put a sibling on the
/// wrong side would yield another digest than `rebuild`.
/// Depends 40% on trusted code (statement 20%, assumptions 20%, plumbing 0%) of 275 lines.
pub(crate) fn completeness<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::Completeness<E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let position = input.peak.position;
    let height = input.peak.height;
    let start = input.peak.start;
    let elements: &[E] = &input.elements;
    let index = input.index;
    if !fills(height, start, elements) || index >= 1u64 << height {
        return true;
    }
    let all = Inputs {
        start: 0,
        end: elements.len() as u64,
        elements,
        siblings: &[],
    };
    let mut unused = Vec::new();
    let peak = match rebuild(nodes, position, height, start, &all, 0, false, &mut unused) {
        Ok((peak, _)) => peak,
        Err(_) => return false,
    };
    let mut path = Vec::new();
    if !siblings(nodes, position, height, start, &all, index, &mut path) {
        return false;
    }
    match opened_peaks(
        nodes,
        &one_peak(position, height, start),
        start + index,
        elements[(start + index) as usize].as_ref(),
        &path,
    ) {
        Ok(peaks) => same(&peaks[0], &peak),
        Err(_) => false,
    }
}

/// **No leaf of a peak opens to two elements without a collision.** (Safety.) Two openings
/// `input.a` and `input.b` of different elements at the same `input.location` of the peak
/// `input.peak`, which production's `opened_peaks` accepts with the same digest, as openings of a
/// structure whose only peak it is, yield a collision in the hash.
/// Both openings are chosen by the adversary; the peak's shape is trusted. It rules out opening one
/// leaf of a peak to two elements, the step that `root_binding` extends to the root. The digests of
/// the openings are arbitrary, and a `reconstruct` that left an input out of a hash would let two
/// openings agree with no collision.
/// Depends 69% on trusted code (statement 22%, assumptions 2%, plumbing 45%) of 309 lines.
pub(crate) fn binding<N: Nodes>(nodes: &N, input: &inputs::Binding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let position = input.peak.position;
    let height = input.peak.height;
    let start = input.peak.start;
    let location = input.location;
    let a: &[u8] = &input.a.element;
    let pa: &[N::Digest] = &input.a.siblings;
    let b: &[u8] = &input.b.element;
    let pb: &[N::Digest] = &input.b.siblings;
    if bytes_eq(a, b) {
        return true;
    }
    let layout = one_peak(position, height, start);
    match (
        opened_peaks(nodes, &layout, location, a, pa),
        opened_peaks(nodes, &layout, location, b, pb),
    ) {
        (Ok(da), Ok(db)) => {
            if !same(&da[0], &db[0]) {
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

/// **No location opens to two elements or two sizes under one root without a collision.** (Safety.)
/// Two single-element proofs `input.a` and `input.b` at the same `input.location` that
/// production's `root_digest` accepts, with the leaf counts and inactive peaks they claim, are for
/// a location below each leaf count, so a location has a fixed meaning under a root. If they
/// differ in the element or in the size they claim, and give the same root, they yield a collision
/// in the hash: the root commits to the elements and to the size. Both proofs are chosen by the
/// adversary; nothing about the structure is trusted. It rules out a server proving two elements
/// at one location, or a proof that verifies against a root of another size; `single_range`
/// carries it to production's verifier, and `value_binding` and `commit_binding` build on it. The
/// sizes are the adversary's, so a `root_digest` that did not commit the leaf count and inactive
/// peaks would break it.
/// Depends 44% on trusted code (statement 13%, assumptions 1%, plumbing 30%) of 486 lines.
pub(crate) fn root_binding<N: Nodes>(nodes: &N, input: &inputs::RootBinding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let location = input.location;
    let a: &[u8] = &input.a.element;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let da: &[N::Digest] = &input.a.proof.digests;
    let b: &[u8] = &input.b.element;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let db: &[N::Digest] = &input.b.proof.digests;
    // A slice of `usize::MAX` digests cannot exist; excluding it keeps the peak list's length
    // representable.
    if da.len() == usize::MAX || db.len() == usize::MAX {
        return true;
    }
    match (
        root_digest(nodes, na, ia, location, a, da),
        root_digest(nodes, nb, ib, location, b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if location >= na || location >= nb {
                return false;
            }
            if (bytes_eq(a, b) && na == nb && ia == ib) || !same(&ra, &rb) {
                return true;
            }
            match extract_root(nodes, location, a, na, ia, da, location, b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **Production's single-element proofs agree with `root_digest`.** (Safety.) A range proof
/// `input.proof` of the one element `elements[0]` from location `start` that production's
/// `range_root` accepts gives the same root under production's `root_digest`. So
/// verifying one element by `range_root`, as production does, accepts only what `root_digest`
/// accepts, and every claim about `root_digest` (`root_binding`, `value_binding`,
/// `commit_binding`) holds for it. Production never calls `root_digest`, so without this claim
/// those claims would be about code that does not ship. It equates the roots of two different
/// reconstructions, so a `range.rs` that read the digests in another order or bagged the peaks
/// differently would break it, and every honest one-element proof meets its hypothesis.
/// Depends 7% on trusted code (statement 6%, assumptions 1%, plumbing 0%) of 593 lines.
pub(crate) fn single_range<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::SingleRange<N::Digest, E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let leaves = input.proof.proof.leaves;
    let inactive = input.proof.proof.inactive;
    let location = input.proof.start;
    let elements: &[E] = &input.proof.elements;
    let digests: &[N::Digest] = &input.proof.proof.digests;
    // A slice of `usize::MAX` digests cannot exist.
    if elements.len() != 1 || digests.len() == usize::MAX {
        return true;
    }
    let mut unused = Vec::new();
    match range_root(
        nodes,
        leaves,
        inactive,
        location,
        1,
        elements,
        digests,
        false,
        &mut unused,
    ) {
        Ok(range) => {
            let element = elements[0].as_ref();
            match root_digest(nodes, leaves, inactive, location, element, digests) {
                Ok(single) => same(&range, &single),
                Err(_) => false,
            }
        }
        Err(_) => true,
    }
}

/// **Two range proofs under one root agree at every shared location, or collide.** (Safety.) Two
/// range proofs `input.a` and `input.b` whose ranges both hold `input.location`, that give
/// different elements there and that production's `range_root` accepts with the same root yield a
/// collision in the hash. Both proofs are the adversary's, including the ranges, the leaf counts
/// and the inactive peaks they claim. A single-element proof is a range proof of one element, so
/// this binds every location a range or single-element proof opens against every other proof of
/// it. It rules out a server that proves a range disagreeing with another proof under the same
/// root, against `verify_range_inclusion` itself. The ranges may start and end anywhere, so the
/// location may sit in different peaks of different layouts, and a `range_root` that did not tie
/// each element to its position would break it.
/// Depends 47% on trusted code (statement 10%, assumptions 0%, plumbing 37%) of 1046 lines.
pub(crate) fn range_binding<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::RangeBinding<N::Digest, E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let location = input.location;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let sa = input.a.start;
    let ea: &[E] = &input.a.elements;
    let da: &[N::Digest] = &input.a.proof.digests;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let sb = input.b.start;
    let eb: &[E] = &input.b.elements;
    let db: &[N::Digest] = &input.b.proof.digests;
    // Slices of `usize::MAX` entries cannot exist.
    if da.len() == usize::MAX
        || db.len() == usize::MAX
        || ea.len() == usize::MAX
        || eb.len() == usize::MAX
    {
        return true;
    }
    if location < sa
        || location - sa >= ea.len() as u64
        || location < sb
        || location - sb >= eb.len() as u64
    {
        return true;
    }
    let a = ea[(location - sa) as usize].as_ref();
    let b = eb[(location - sb) as usize].as_ref();
    if bytes_eq(a, b) {
        return true;
    }
    let mut unused = Vec::new();
    match (
        range_root(
            nodes,
            na,
            ia,
            sa,
            ea.len() as u64,
            ea,
            da,
            false,
            &mut unused,
        ),
        range_root(
            nodes,
            nb,
            ib,
            sb,
            eb.len() as u64,
            eb,
            db,
            false,
            &mut unused,
        ),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            match extract_range(
                nodes, location, a, b, na, ia, sa, ea, da, nb, ib, sb, eb, db,
            ) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **Two multi-proofs under one root agree at every shared location, or collide.** (Safety.) Two
/// multi-proofs `input.a` and `input.b` that both select `input.location`, at the index
/// `input.index_a` of the locations of `input.a` and `input.index_b` of those of `input.b`, that
/// give different elements there and that production's `multi_root` accepts with the same root
/// yield a collision in the hash. Both proofs are the adversary's, including the selected
/// locations, the positions, the leaf counts and the inactive peaks they claim, and so are the
/// indices. The indices are arbitrary, so the claim holds whatever `multi_root` does with a
/// location listed twice or out of order. It rules out a server that proves another element at a
/// location through `verify_multi_inclusion`, including one proof that lists a location twice with
/// two elements (take `input.a` and `input.b` to be the same proof). The positions are the
/// adversary's, so a `multi_root` that trusted them to place an element would break it.
/// Depends 54% on trusted code (statement 12%, assumptions 1%, plumbing 41%) of 799 lines.
pub(crate) fn multi_binding<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::MultiBinding<N::Digest, E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let location = input.location;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let ka = input.index_a;
    let la: &[u64] = &input.a.locations;
    let ea: &[E] = &input.a.elements;
    let pa: &[u64] = &input.a.positions;
    let da: &[N::Digest] = &input.a.proof.digests;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let kb = input.index_b;
    let lb: &[u64] = &input.b.locations;
    let eb: &[E] = &input.b.elements;
    let pb: &[u64] = &input.b.positions;
    let db: &[N::Digest] = &input.b.proof.digests;
    // Slices of `usize::MAX` entries cannot exist.
    if la.len() == usize::MAX
        || ea.len() == usize::MAX
        || pa.len() == usize::MAX
        || da.len() == usize::MAX
        || lb.len() == usize::MAX
        || eb.len() == usize::MAX
        || pb.len() == usize::MAX
        || db.len() == usize::MAX
    {
        return true;
    }
    if ka >= la.len() || ka >= ea.len() || kb >= lb.len() || kb >= eb.len() {
        return true;
    }
    if la[ka] != location || lb[kb] != location {
        return true;
    }
    let a = ea[ka].as_ref();
    let b = eb[kb].as_ref();
    if bytes_eq(a, b) {
        return true;
    }
    let inputs_a = Multi {
        locations: la,
        elements: ea,
        positions: pa,
        digests: da,
    };
    let inputs_b = Multi {
        locations: lb,
        elements: eb,
        positions: pb,
        digests: db,
    };
    match (
        multi_root(nodes, na, ia, &inputs_a),
        multi_root(nodes, nb, ib, &inputs_b),
    ) {
        (Some(ra), Some(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            match extract_multi(nodes, location, a, b, na, ia, &inputs_a, nb, ib, &inputs_b) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **An honest multi-proof is accepted with the honest root.** (Safety and liveness.) For a
/// structure whose leaf at each location `i` holds `input.elements[i]`, every set of locations
/// `input.locations` that `input.chosen` holds the elements of, strictly ascending, is accepted by
/// production's `multi_root` with the honest root for `input.inactive` inactive peaks, when the
/// proof lists every node of the structure with its honest digest, by position, in ascending
/// order.
///
/// The honest root and nodes are those that production's `range_root` of `range.rs` gives from
/// all the leaves and no digest: the root it returns for the range of every location, and the
/// nodes it collects on the way, which are every node of every peak. So the claim says that
/// `multi_root` agrees with `range_root` on honest data.
///
/// The claim holds for every geometry, but speaks only of those whose nodes have distinct
/// positions: it sorts the honest nodes by position with `sort_nodes` and returns `true` without a
/// check if they do not ascend strictly then, or if `range_root` reports `InvalidSize` or
/// `InvalidProof`: the structure has no peaks for this size, more than 64 peaks or peaks that do
/// not tile the leaves, or there is no fold for `input.inactive`. Any other error of `range_root`
/// fails the claim, so the claim also says that `range_root` reports no other on all the leaves.
/// Listing every node, not only the witnesses that `multi_proof_positions` selects, shows that
/// `multi.rs` rejects no honest proof; that those witnesses suffice is not proved, and the fuzzer
/// checks it. The claim excludes structures of more than `usize::MAX / 4` leaves, which cannot
/// exist in memory.
///
/// Without it, a `multi_root` that rejects every proof would satisfy `multi_binding`. The
/// hypotheses hold on production's MMR and MMB, which the fuzzer asserts with
/// `multi_completeness_applies`, and the claim pins the root to the one `range_root` gives.
/// Depends 16% on trusted code (statement 12%, assumptions 4%, plumbing 0%) of 718 lines.
pub(crate) fn multi_completeness<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::MultiCompleteness<E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let inactive = input.inactive;
    let elements: &[E] = &input.elements;
    let locations: &[u64] = &input.locations;
    let chosen: &[E] = &input.chosen;
    if elements.len() > usize::MAX / 4 {
        return true;
    }
    let leaves = elements.len() as u64;
    if locations.len() == 0
        || chosen.len() != locations.len()
        || descends(locations, 0)
        || !selects(chosen, locations, elements, 0)
    {
        return true;
    }
    let mut honest_nodes = Vec::new();
    let honest = match range_root(
        nodes,
        leaves,
        inactive,
        0,
        leaves,
        elements,
        &[],
        true,
        &mut honest_nodes,
    ) {
        Ok(honest) => honest,
        Err(Error::InvalidSize) | Err(Error::InvalidProof) => return true,
        Err(_) => return false,
    };
    let mut sorted_positions = Vec::new();
    let mut sorted_digests = Vec::new();
    sort_nodes(&honest_nodes, 0, &mut sorted_positions, &mut sorted_digests);
    if descends(&sorted_positions, 0) {
        return true;
    }
    let inputs = Multi {
        locations,
        elements: chosen,
        positions: &sorted_positions,
        digests: &sorted_digests,
    };
    match multi_root(nodes, leaves, inactive, &inputs) {
        None => false,
        Some(root) => same(&root, &honest),
    }
}
