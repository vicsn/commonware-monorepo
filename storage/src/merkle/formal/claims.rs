//! The claims about single-element verification. Every function here returns `true` on every
//! input, for every [`Nodes`] whose operations return; Lean proves it for each function of this
//! module, and fails if one is missing.

use super::{
    super::{
        overlay::{read, replay, resolve},
        proof::{
            element::{Nodes, fold_peaks, root_digest},
            multi::{Multi, find, multi_root},
            range::{range_root, valid_peaks},
        },
    },
    extract::{extract, extract_multi, extract_range, extract_root},
    harness::{Changes, Plain, Ranged, peak_digest},
    model::{peak_nodes, siblings, sort_nodes, subtree},
};
use alloc::vec::Vec;
use terms::{
    at_record, bytes_eq, chained, descends, fills, holds_applied, is_collision, same, same_node,
    selects,
};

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

/// **In range.** A single-element proof that production's `root_digest` accepts is for a
/// location below the leaf count it claims, so a location has a fixed meaning under a root.
pub(crate) fn in_range<N: Nodes>(
    nodes: &N,
    leaves: u64,
    inactive: usize,
    location: u64,
    element: &[u8],
    digests: &[N::Digest],
) -> bool {
    // A slice of `usize::MAX` digests cannot exist.
    if digests.len() == usize::MAX {
        return true;
    }
    match root_digest(nodes, leaves, inactive, location, element, digests) {
        Ok(_) => location < leaves,
        Err(_) => true,
    }
}

/// **Size binding.** Two single-element proofs at the same `location`, of any elements, that
/// production's `root_digest` accepts with the same root but that claim different leaf counts
/// or inactive peaks yield a collision in the hash: the root commits to the size.
#[allow(clippy::too_many_arguments)]
pub(crate) fn size_binding<N: Nodes>(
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
    if (na == nb && ia == ib) || da.len() == usize::MAX || db.len() == usize::MAX {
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

/// **Single range.** A range proof of the one element `elements[0]` that production's `range_root` accepts gives the
/// same root under production's `root_digest` over [`Ranged`]. So verifying one element by
/// `range_root`, as production does, accepts only what `root_digest` accepts, and every claim
/// about `root_digest` (root, size and keyless binding, in range) holds for it.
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

/// **Range binding.** Two range proofs whose ranges both hold `location`, of the elements `ea`
/// from location `sa` and `eb` from `sb`, that give different elements there and that
/// production's `range_root` accepts with the same root yield a collision in the hash. Both
/// proofs are the adversary's, including the ranges, the leaf counts and the inactive peaks they
/// claim. A single-element proof is a range proof of one element, so this binds every location a
/// range or single-element proof opens against every other proof of it.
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

/// **Multi-proof binding.** Two multi-proofs that both select `location`, `a` of the elements
/// `ea` at the locations `la` with the digests `da` at the positions `pa`, and `b` likewise, that
/// give different elements there and that production's `multi_root` accepts with the same root
/// yield a collision in the hash. Both proofs are the adversary's, including the selected
/// locations, the positions, the leaf counts and the inactive peaks they claim.
#[allow(clippy::too_many_arguments)]
pub(crate) fn multi_binding<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    location: u64,
    na: u64,
    ia: usize,
    la: &[u64],
    ea: &[E],
    pa: &[u64],
    da: &[N::Digest],
    nb: u64,
    ib: usize,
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
    let ka = match find(la, location, 0, la.len()) {
        Some(index) => index,
        None => return true,
    };
    let kb = match find(lb, location, 0, lb.len()) {
        Some(index) => index,
        None => return true,
    };
    if ka >= ea.len() || kb >= eb.len() {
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

/// **Multi-proof strictness.** A multi-proof that production's `multi_root` accepts selects at
/// least one element and gives one element for each selected location and one digest for each
/// position; its locations and its positions are strictly ascending, so no location repeats and
/// none is out of order. Equivalently, `multi_root` rejects every input that lacks one of these.
/// Both sequences are the adversary's, as are the leaf count and the inactive peaks.
///
/// `multi_binding` needs this: it looks a location up in a sorted list, which finds the only
/// entry for it only if no location repeats.
pub(crate) fn multi_rejects<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    leaves: u64,
    inactive: usize,
    locations: &[u64],
    elements: &[E],
    positions: &[u64],
    digests: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let malformed = locations.len() == 0
        || locations.len() != elements.len()
        || positions.len() != digests.len()
        || descends(locations, 0)
        || descends(positions, 0);
    if !malformed {
        return true;
    }
    let inputs = Multi {
        locations,
        elements,
        positions,
        digests,
    };
    match multi_root(nodes, leaves, inactive, &inputs) {
        None => true,
        Some(_) => false,
    }
}

/// **Multi-proof completeness.** For a structure whose leaf at each location `i` holds
/// `elements[i]`, every set of locations that `chosen` holds the elements of, strictly
/// ascending, is accepted by production's `multi_root` with the honest root, when the proof lists
/// every node of the structure with its honest digest, by position, in ascending order.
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

/// **Overlay matches apply.** Reading the node at `pos` through a merkleized batch over its base,
/// as production does (`resolve` over the batch's records, then `read` of the base if they do not
/// write the node), gives the node that `read` gives after `replay` applies the batch to the base,
/// compared by bytes. The one exception is a node the base has pruned and not pinned: the batch
/// may still hold a digest for it, but the applied structure drops it, so `read` gives nothing.
///
/// The batch's records are `ancestors`, oldest first, then `tip`, its own; `store` is the base, and
/// `start` the first record it has not applied, as production's `Mem::validate_batch` returns it.
/// The claim assumes what holds of production's records and `validate_batch` (`chained` and
/// `at_record`), and that the base holds at `pos` what the records it has applied wrote there
/// (`holds_applied`), which this claim, applied to the earlier batch, guarantees. Each record's
/// overwrites are written in any order, so the claim holds for every iteration order of
/// production's hash map. It excludes structures of `usize::MAX` retained nodes or more, which
/// cannot exist in memory.
pub(crate) fn overlay_matches_apply<D: Copy + AsRef<[u8]>>(
    mut store: Plain<D>,
    ancestors: &[Changes<D>],
    tip: &Changes<D>,
    start: usize,
    pos: u64,
) -> bool {
    if !chained(ancestors, tip, 0)
        || !at_record(&store, ancestors, tip, start)
        || !holds_applied(&store, ancestors, start, pos)
    {
        return true;
    }
    let base = read(&store, pos);
    let overlay = match resolve(tip, ancestors, pos) {
        Some(digest) => Some(digest),
        None => base,
    };
    let boundary = store.boundary;
    replay(&mut store, ancestors, start, tip);
    let applied = read(&store, pos);
    match base {
        // Pruned and not pinned: the applied structure drops the node.
        None if pos < boundary => match applied {
            Some(_) => false,
            None => true,
        },
        _ => same_node(&overlay, &applied),
    }
}

/// The terms the claims are stated in: byte equality, strict order and what a collision is. Lean
/// checks every function of [`super`] as a claim, so these live in a module of their own.
pub(crate) mod terms {
    use super::{
        super::{
            super::overlay::{read, resolve},
            harness::{Changes, Plain},
        },
        Nodes,
    };
    use alloc::vec::Vec;

    /// Whether `a` and `b` are both absent or both present with the same bytes.
    pub(crate) fn same_node<D: AsRef<[u8]>>(a: &Option<D>, b: &Option<D>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => same(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    /// Whether no two of `entries[i..]` share a position and each position is below `bound`, as
    /// the overwrites of a record are: a hash map keyed by position, below the size before it.
    pub(crate) fn below_distinct<D>(entries: &[(u64, D)], bound: u64, i: usize) -> bool {
        if i >= entries.len() {
            return true;
        }
        if entries[i].0 >= bound || occurs(entries, entries[i].0, i + 1) {
            return false;
        }
        below_distinct(entries, bound, i + 1)
    }

    /// Whether one of `entries[i..]` is at `pos`.
    pub(crate) fn occurs<D>(entries: &[(u64, D)], pos: u64, i: usize) -> bool {
        if i >= entries.len() {
            return false;
        }
        entries[i].0 == pos || occurs(entries, pos, i + 1)
    }

    /// Whether `record`'s size does not overflow and its overwrites are distinct and below the
    /// size before it.
    pub(crate) fn well_formed<D>(record: &Changes<D>) -> bool {
        record.appended.len() as u64 <= u64::MAX - record.parent_size
            && below_distinct(&record.overwrites, record.parent_size, 0)
    }

    /// Whether the records `ancestors[i..]` and then `tip` are well formed and each begins at the
    /// size the one before it ends at, as production's records do.
    pub(crate) fn chained<D>(ancestors: &[Changes<D>], tip: &Changes<D>, i: usize) -> bool {
        if i >= ancestors.len() {
            return well_formed(tip);
        }
        let record = &ancestors[i];
        if !well_formed(record) {
            return false;
        }
        let next = if i + 1 < ancestors.len() {
            ancestors[i + 1].parent_size
        } else {
            tip.parent_size
        };
        next == record.parent_size + record.appended.len() as u64 && chained(ancestors, tip, i + 1)
    }

    /// Whether `store` is at the size before the record `start` (`tip` if `start` is
    /// `ancestors.len()`), as `Mem::validate_batch` checks, and the records' end leaves fewer than
    /// `usize::MAX` retained nodes.
    pub(crate) const fn at_record<D>(
        store: &Plain<D>,
        ancestors: &[Changes<D>],
        tip: &Changes<D>,
        start: usize,
    ) -> bool {
        if start > ancestors.len() || store.nodes.len() as u64 > u64::MAX - store.boundary {
            return false;
        }
        let parent_size = if start < ancestors.len() {
            ancestors[start].parent_size
        } else {
            tip.parent_size
        };
        let end = tip.parent_size + tip.appended.len() as u64;
        store.boundary + store.nodes.len() as u64 == parent_size
            && end >= store.boundary
            && end - store.boundary < usize::MAX as u64
    }

    /// Whether `store` holds at `pos` the node that the records it has applied,
    /// `ancestors[..start]`, wrote there, if they wrote it, unless `store` has pruned it.
    pub(crate) fn holds_applied<D: Copy + AsRef<[u8]>>(
        store: &Plain<D>,
        ancestors: &[Changes<D>],
        start: usize,
        pos: u64,
    ) -> bool {
        if start == 0 {
            return true;
        }
        match resolve(&ancestors[start - 1], &ancestors[0..start - 1], pos) {
            Some(written) => match read(store, pos) {
                Some(held) => same(&held, &written),
                None => pos < store.boundary,
            },
            None => true,
        }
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
