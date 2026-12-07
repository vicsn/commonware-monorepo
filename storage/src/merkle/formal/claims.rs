//! The claims about single-element verification. Every function here returns `true` on every
//! input, for every [`Nodes`] whose operations return; Lean proves it for each function of this
//! module, and fails if one is missing.

use super::{
    super::proof::{
        element::{Nodes, fold_peaks, root_digest},
        multi::{Multi, multi_root},
        range::{range_root, valid_peaks},
    },
    harness::{
        Ranged,
        extract::{extract, extract_multi, extract_range, extract_root},
        peak_digest,
    },
    model::{peak_nodes, siblings, sort_nodes, subtree},
};
use alloc::vec::Vec;
use terms::{bytes_eq, descends, fills, is_collision, same, selects};

/// **An honest opening is accepted with the peak's digest.** (Safety and liveness.) For a structure
/// whose leaf at each location `i` holds `elements[i]`, and its peak at `position` with `2^height`
/// leaves from location `start`, the honest opening of the peak's leaf at `index` is accepted and
/// yields the peak's digest. Without it, a `reconstruct` that rejects every opening would satisfy
/// every binding claim. The hypothesis holds for every peak of an honest structure, and the claim
/// pins the digest, not only acceptance: a `reconstruct` that put a sibling on the wrong side would
/// yield another digest.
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

/// **No leaf of a peak opens to two elements without a collision.** (Safety.) Two openings of
/// different elements `a` and `b` at the same `location` of the peak at `position` with `2^height`
/// leaves from location `start`, which `peak_digest` accepts with the same digest, yield a
/// collision in the hash. Both openings are chosen by the adversary; the peak's shape is trusted.
/// It rules out opening one leaf of a peak to two elements, the step that `root_binding` extends to
/// the root. The digests of the openings are arbitrary, and a `reconstruct` that left an input out
/// of a hash would let two openings agree with no collision.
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

/// **No location opens to two elements or two sizes under one root without a collision.** (Safety.)
/// Two single-element proofs at the same `location` that production's `root_digest` accepts, with
/// the leaf counts `na` and `nb` and the inactive peaks `ia` and `ib` they claim, are for a
/// location below each leaf count, so a location has a fixed meaning under a root. If they differ
/// in the element or in the size they claim, and give the same root, they yield a collision in the
/// hash: the root commits to the elements and to the size. Both proofs are chosen by the adversary;
/// nothing about the structure is trusted. It rules out a server proving two elements at one
/// location, or a proof that verifies against a root of another size; `single_range` carries it to
/// production's verifier, and `value_binding` and `commit_binding` build on it. The sizes are the
/// adversary's, so a `root_digest` that did not commit the leaf count and inactive peaks would
/// break it.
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
            match extract_root(nodes, location, a, na, ia, da, b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **Production's single-element proofs agree with `root_digest`.** (Safety.) A range proof of the
/// one element `elements[0]` that production's `range_root` accepts gives the same root under
/// production's `root_digest` over [`Ranged`]. So verifying one element by `range_root`, as
/// production does, accepts only what `root_digest` accepts, and every claim about `root_digest`
/// (`root_binding`, `value_binding`, `commit_binding`) holds for it. Production never calls
/// `root_digest`, so without this claim those claims would be about code that does not ship. It
/// equates the roots of two different reconstructions, so a `range.rs` that read the digests in
/// another order or bagged the peaks differently would break it, and every honest one-element proof
/// meets its hypothesis.
pub(crate) fn single_range<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    leaves: u64,
    inactive: usize,
    location: u64,
    elements: &[E],
    digests: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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
            match root_digest(
                &Ranged { nodes },
                leaves,
                inactive,
                location,
                element,
                digests,
            ) {
                Ok(single) => same(&range, &single),
                Err(_) => false,
            }
        }
        Err(_) => true,
    }
}

/// **Two range proofs under one root agree at every shared location, or collide.** (Safety.) Two
/// range proofs whose ranges both hold `location`, of the elements `ea` from location `sa` and `eb`
/// from `sb`, that give different elements there and that production's `range_root` accepts with
/// the same root yield a collision in the hash. Both proofs are the adversary's, including the
/// ranges, the leaf counts and the inactive peaks they claim. A single-element proof is a range
/// proof of one element, so this binds every location a range or single-element proof opens against
/// every other proof of it. It rules out a server that proves a range disagreeing with another
/// proof under the same root, against `verify_range_inclusion` itself. The ranges may start and end
/// anywhere, so the location may sit in different peaks of different layouts, and a `range_root`
/// that did not tie each element to its position would break it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn range_binding<N: Nodes, E: AsRef<[u8]>>(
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
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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
            match extract_range(nodes, location, na, ia, sa, ea, da, nb, ib, sb, eb, db) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **Two multi-proofs under one root agree at every shared location, or collide.** (Safety.) Two
/// multi-proofs that both select `location`, at the index `ka` of the locations `la` and `kb` of
/// `lb`, `a` of the elements `ea` at the locations `la` with the digests `da` at the positions
/// `pa`, and `b` likewise, that give different elements there and that production's `multi_root`
/// accepts with the same root yield a collision in the hash. Both proofs are the adversary's,
/// including the selected locations and their indices, the positions, the leaf counts and the
/// inactive peaks they claim. The indices are arbitrary, so the claim holds whatever `multi_root`
/// does with a location listed twice or out of order. It rules out a server that proves another
/// element at a location through `verify_multi_inclusion`, including one proof that lists a
/// location twice with two elements (take `a` and `b` to be the same proof). The positions are the
/// adversary's, so a `multi_root` that trusted them to place an element would break it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn multi_binding<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    location: u64,
    na: u64,
    ia: usize,
    ka: usize,
    la: &[u64],
    ea: &[E],
    pa: &[u64],
    da: &[N::Digest],
    nb: u64,
    ib: usize,
    kb: usize,
    lb: &[u64],
    eb: &[E],
    pb: &[u64],
    db: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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
            match extract_multi(nodes, location, na, ia, &inputs_a, nb, ib, &inputs_b) {
                None => false,
                Some(collision) => is_collision(nodes, a, b, collision),
            }
        }
        _ => true,
    }
}

/// **An honest multi-proof is accepted with the honest root.** (Safety and liveness.) For a
/// structure whose leaf at each location `i` holds `elements[i]`, every set of locations that
/// `chosen` holds the elements of, strictly ascending, is accepted by production's `multi_root`
/// with the honest root, when the proof lists every node of the structure with its honest digest,
/// by position, in ascending order.
///
/// The claim holds for every geometry, but speaks only of those whose nodes have distinct
/// positions: it sorts the honest nodes by position with `sort_nodes` and returns `true` without a
/// check if they do not ascend strictly then, if the peaks do not tile the leaves, or if the honest
/// root does not exist for `inactive`. The honest root is the
/// one `fold_peaks` and `commit` make of the honest peak digests, as `multi_root` makes its own.
/// Listing every node, not only the witnesses that `multi_proof_positions` selects, shows that
/// `multi.rs` rejects no honest proof; that those witnesses suffice is not proved, and the fuzzer
/// checks it. The claim excludes structures of more than `usize::MAX / 4` leaves, which cannot
/// exist in memory.
///
/// Without it, a `multi_root` that rejects every proof would satisfy `multi_binding`. The
/// hypotheses hold on production's MMR and MMB, which the fuzzer asserts with
/// `multi_completeness_applies`, and the claim pins the root to the honest one.
pub(crate) fn multi_completeness<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    inactive: usize,
    elements: &[Vec<u8>],
    locations: &[u64],
    chosen: &[E],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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
    let peaks = match nodes.peaks(leaves) {
        Some(peaks) => peaks,
        None => return true,
    };
    if peaks.len() > 64 || !valid_peaks(&peaks, 0, 0, leaves) {
        return true;
    }
    let mut positions = Vec::new();
    let mut digests = Vec::new();
    let mut list = Vec::new();
    peak_nodes(
        nodes,
        &peaks,
        0,
        elements,
        &mut positions,
        &mut digests,
        &mut list,
    );
    let mut sorted_positions = Vec::new();
    let mut sorted_digests = Vec::new();
    sort_nodes(
        &positions,
        &digests,
        0,
        &mut sorted_positions,
        &mut sorted_digests,
    );
    if descends(&sorted_positions, 0) {
        return true;
    }
    let folded = match fold_peaks(nodes, inactive, &list) {
        Some(folded) => folded,
        None => return true,
    };
    let honest = nodes.commit(leaves, inactive, &folded);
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

/// The terms the claims are stated in: byte equality, strict order and what a collision is. Lean
/// checks every function of [`super`] as a claim, so these live in a module of their own.
pub(crate) mod terms {
    use super::Nodes;
    use alloc::vec::Vec;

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
}
