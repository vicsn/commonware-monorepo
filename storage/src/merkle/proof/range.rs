//! Reconstruction of the root from a range of consecutive elements, the sibling digests of their
//! paths and the digests of the other peaks.
//!
//! Range verification runs this. It lays out the proof's digests from the structure's peaks as
//! `Blueprint` does, rebuilds every peak that overlaps the range, and folds and commits the peak
//! list with [`fold_peaks`] and `commit` as `Hasher::root_with_folded_peaks` does. Like
//! `element.rs`, the file depends on nothing else in the crate, so that `verification/merkle`
//! can compile it unchanged and extract it to Lean with Aeneas.

// Explicit matches keep the code in the subset Aeneas translates.
#![allow(
    clippy::option_if_let_else,
    clippy::question_mark,
    clippy::implicit_saturating_sub
)]

use super::element::{Error, Nodes, Peak, fold_peaks};
use alloc::vec::Vec;

/// Where the digests of a range proof go, given the structure's peaks.
///
/// The proof's digests are, in order: one accumulator of the first `folded` peaks if `folded`
/// is positive, the other peaks before the range, the first `listed_after` peaks after the
/// range, one accumulator of the remaining peaks after the range if any, and then the sibling
/// digests of the overlapping peaks in left-first depth-first order.
pub(crate) struct RangeLayout {
    /// Index of the first peak that overlaps the range.
    pub(crate) first: usize,
    /// One past the index of the last peak that overlaps the range.
    pub(crate) last: usize,
    /// Peaks before the range folded into the leading accumulator.
    pub(crate) folded: usize,
    /// Peaks after the range listed individually.
    pub(crate) listed_after: usize,
}

/// Whether `peak`'s leaves all lie before location `start`.
const fn ends_before(peak: &Peak, start: u64) -> bool {
    peak.height < 64 && peak.start <= start && start - peak.start >= 1u64 << peak.height
}

/// The layout of a proof of the locations `[start, end)` among `peaks`, which cover the
/// structure's leaves in order, for a proof that commits `inactive` peaks as inactive. Peaks
/// before the range fold into the accumulator if they are inactive or the bagging is forward;
/// under backward bagging, the active peaks after the range collapse into the trailing
/// accumulator. Returns `None` if no peak overlaps the range or `inactive` exceeds the peaks.
pub(crate) fn range_layout(
    peaks: &[Peak],
    inactive: usize,
    backward: bool,
    start: u64,
    end: u64,
) -> Option<RangeLayout> {
    let mut first = 0;
    while first < peaks.len() && ends_before(&peaks[first], start) {
        first += 1;
    }
    let mut last = first;
    while last < peaks.len() && peaks[last].start < end {
        last += 1;
    }
    if first == last || inactive > peaks.len() {
        return None;
    }
    let after = peaks.len() - last;
    let (folded, listed_after) = if backward {
        let folded = if inactive < first { inactive } else { first };
        let listed = if inactive > last { inactive - last } else { 0 };
        (folded, if listed < after { listed } else { after })
    } else {
        (first, after)
    };
    Some(RangeLayout {
        first,
        last,
        folded,
        listed_after,
    })
}

/// The number of sibling digests a range proof holds for the subtree with `2^height` leaves, the
/// first at location `first`: one for a subtree wholly outside `[start, end)`, none for a leaf
/// inside it, and the counts of both halves otherwise.
pub(crate) fn sibling_count(height: u32, first: u64, start: u64, end: u64) -> usize {
    if height >= 64 {
        return 0;
    }
    if first >= end || (first < start && start - first >= 1u64 << height) {
        return 1;
    }
    if height == 0 {
        return 0;
    }
    let half = 1u64 << (height - 1);
    let left = sibling_count(height - 1, first, start, end);
    let right = sibling_count(height - 1, first + half, start, end);
    left + right
}

/// The peak list of a range proof and how to fold it. `folded`, `first` and `last` are read by
/// the claims in `spec.rs`.
#[cfg_attr(not(feature = "fuzzing"), allow(dead_code))]
pub(crate) struct Listed<D> {
    /// The peak list: the leading accumulator, the peaks before the range, the rebuilt peaks,
    /// the peaks after the range, and the trailing accumulator, as the proof has them.
    pub(crate) list: Vec<D>,
    /// The entries of `list` to fold oldest first before the rest is bagged.
    pub(crate) to_fold: usize,
    /// Peaks of the structure that the leading accumulator stands for.
    pub(crate) folded: usize,
    /// Index of the first peak that overlaps the range.
    pub(crate) first: usize,
    /// One past the index of the last peak that overlaps the range.
    pub(crate) last: usize,
}

/// What [`rebuild`] reads: the proven range `[start, end)`, its elements and the siblings.
pub(crate) struct Inputs<'a, E, D> {
    /// The first proven location.
    pub(crate) start: u64,
    /// One past the last proven location.
    pub(crate) end: u64,
    /// The proven elements, in location order.
    pub(crate) elements: &'a [E],
    /// The sibling digests, in left-first depth-first order.
    pub(crate) siblings: &'a [D],
}

/// Rebuilds the subtree at `position` with `2^height` leaves, the first at location `first`, from
/// the elements at `next` onward and the siblings at `cursor` onward. Returns the digest and the
/// indices of the first unread element and sibling. A subtree wholly outside the range is one
/// sibling digest. With `collect`, appends the position and digest of both children of every
/// rebuilt node to `collected`, children before parents.
#[allow(clippy::too_many_arguments)]
pub(crate) fn rebuild<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    position: u64,
    height: u32,
    first: u64,
    inputs: &Inputs<'_, E, N::Digest>,
    next: usize,
    cursor: usize,
    collect: bool,
    collected: &mut Vec<(u64, N::Digest)>,
) -> Result<(N::Digest, usize, usize), Error> {
    if height >= 64 {
        return Err(Error::InvalidSize);
    }
    let outside =
        first >= inputs.end || (first < inputs.start && inputs.start - first >= 1u64 << height);
    if outside {
        if cursor >= inputs.siblings.len() {
            return Err(Error::MissingDigests);
        }
        return Ok((inputs.siblings[cursor], next, cursor + 1));
    }
    if height == 0 {
        if next >= inputs.elements.len() {
            return Err(Error::MissingElements);
        }
        let digest = nodes.leaf_digest(position, inputs.elements[next].as_ref());
        return Ok((digest, next + 1, cursor));
    }
    let (left, right) = nodes.children(position, height);
    let half = 1u64 << (height - 1);
    let (left_digest, next, cursor) = match rebuild(
        nodes,
        left,
        height - 1,
        first,
        inputs,
        next,
        cursor,
        collect,
        collected,
    ) {
        Ok(result) => result,
        Err(error) => return Err(error),
    };
    let (right_digest, next, cursor) = match rebuild(
        nodes,
        right,
        height - 1,
        first + half,
        inputs,
        next,
        cursor,
        collect,
        collected,
    ) {
        Ok(result) => result,
        Err(error) => return Err(error),
    };
    if collect {
        collected.push((left, left_digest));
        collected.push((right, right_digest));
    }
    Ok((
        nodes.node_digest(position, &left_digest, &right_digest),
        next,
        cursor,
    ))
}

/// Rebuilds `peaks[k..last]`, which overlap the range, in order from the elements at `next` and
/// the siblings at `cursor` onward, and appends their digests to `list`. Returns the indices of
/// the first unread element and sibling. With `collect`, appends to `collected` as [`rebuild`]
/// does, and then each peak's position and digest.
#[allow(clippy::too_many_arguments)]
pub(crate) fn rebuild_peaks<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    peaks: &[Peak],
    k: usize,
    last: usize,
    inputs: &Inputs<'_, E, N::Digest>,
    next: usize,
    cursor: usize,
    collect: bool,
    collected: &mut Vec<(u64, N::Digest)>,
    list: &mut Vec<N::Digest>,
) -> Result<(usize, usize), Error> {
    if k >= last || k >= peaks.len() {
        return Ok((next, cursor));
    }
    let peak = &peaks[k];
    let (digest, next, cursor) = match rebuild(
        nodes,
        peak.position,
        peak.height,
        peak.start,
        inputs,
        next,
        cursor,
        collect,
        collected,
    ) {
        Ok(result) => result,
        Err(error) => return Err(error),
    };
    if collect {
        collected.push((peak.position, digest));
    }
    list.push(digest);
    rebuild_peaks(
        nodes,
        peaks,
        k + 1,
        last,
        inputs,
        next,
        cursor,
        collect,
        collected,
        list,
    )
}

/// The peak list that a range proof gives for `elements` at the `count` locations from `start`,
/// in a structure with `leaves` leaves of which the proof commits `inactive` peaks as inactive,
/// from the proof's `digests`, with how to fold it. The range is `count` long whatever the
/// number of `elements`: missing and extra elements are errors. With `collect`, appends to
/// `collected` the position and digest of every peak listed individually and every node
/// rebuilt, as range verification reports them.
#[allow(clippy::too_many_arguments)]
pub(crate) fn range_list<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    leaves: u64,
    inactive: usize,
    start: u64,
    count: u64,
    elements: &[E],
    digests: &[N::Digest],
    collect: bool,
    collected: &mut Vec<(u64, N::Digest)>,
) -> Result<Listed<N::Digest>, Error> {
    if count == 0 || start >= leaves || count > leaves - start {
        return Err(Error::Outside);
    }
    let end = start + count;
    let peaks = match nodes.peaks(leaves) {
        Some(peaks) => peaks,
        None => return Err(Error::InvalidSize),
    };
    let layout = match range_layout(&peaks, inactive, nodes.backward(), start, end) {
        Some(layout) => layout,
        None => return Err(Error::InvalidSize),
    };

    // The digests: the leading accumulator, the other peaks before the range, the listed peaks
    // after it, the trailing accumulator, then the siblings.
    let leading = if layout.folded > 0 { 1 } else { 0 };
    let after = peaks.len() - layout.last;
    let trailing = if layout.listed_after < after { 1 } else { 0 };
    let listed_before = layout.first - layout.folded;
    let head = leading + listed_before + layout.listed_after + trailing;
    let mut siblings = 0;
    let mut k = layout.first;
    while k < layout.last {
        siblings += sibling_count(peaks[k].height, peaks[k].start, start, end);
        k += 1;
    }
    if digests.len() < head + siblings {
        return Err(Error::MissingDigests);
    }
    if digests.len() > head + siblings {
        return Err(Error::ExtraDigests);
    }

    let mut list = Vec::new();
    let mut i = 0;
    while i < leading + listed_before {
        list.push(digests[i]);
        if collect && i >= leading {
            collected.push((peaks[layout.folded + i - leading].position, digests[i]));
        }
        i += 1;
    }
    let inputs = Inputs {
        start,
        end,
        elements,
        siblings: &digests[head..],
    };
    let (next, cursor) = match rebuild_peaks(
        nodes,
        &peaks,
        layout.first,
        layout.last,
        &inputs,
        0,
        0,
        collect,
        collected,
        &mut list,
    ) {
        Ok(result) => result,
        Err(error) => return Err(error),
    };
    let mut j = 0;
    while j < layout.listed_after {
        let digest = digests[leading + listed_before + j];
        if collect {
            collected.push((peaks[layout.last + j].position, digest));
        }
        list.push(digest);
        j += 1;
    }
    if trailing == 1 {
        list.push(digests[head - 1]);
    }
    if next != elements.len() {
        return Err(Error::ExtraDigests);
    }
    if cursor != inputs.siblings.len() {
        return Err(Error::ExtraDigests);
    }

    // The leading accumulator counts as one inactive peak, with the inactive peaks it does not
    // absorb after it.
    let to_fold = if layout.folded == 0 {
        inactive
    } else if inactive > layout.folded {
        inactive - layout.folded + 1
    } else {
        1
    };
    Ok(Listed {
        list,
        to_fold,
        folded: layout.folded,
        first: layout.first,
        last: layout.last,
    })
}

/// The root that a range proof gives for `elements` at the `count` locations from `start`, in a
/// structure with `leaves` leaves of which the proof commits `inactive` peaks as inactive, from
/// the proof's `digests`: the peak list of [`range_list`], folded and committed. With `collect`,
/// appends to `collected` as [`range_list`] does.
#[allow(clippy::too_many_arguments)]
pub(crate) fn range_root<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    leaves: u64,
    inactive: usize,
    start: u64,
    count: u64,
    elements: &[E],
    digests: &[N::Digest],
    collect: bool,
    collected: &mut Vec<(u64, N::Digest)>,
) -> Result<N::Digest, Error> {
    let listed = match range_list(
        nodes, leaves, inactive, start, count, elements, digests, collect, collected,
    ) {
        Ok(listed) => listed,
        Err(error) => return Err(error),
    };
    match fold_peaks(nodes, listed.to_fold, &listed.list) {
        None => Err(Error::InvalidProof),
        Some(folded) => Ok(nodes.commit(leaves, inactive, &folded)),
    }
}
