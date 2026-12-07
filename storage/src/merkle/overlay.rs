//! Reads through a merkleized batch's records and their replay onto a structure.
//!
//! A merkleized batch keeps one [`Record`] per ancestor its base had not applied, and its own.
//! [`resolve`] reads a node from those records, newest first, as
//! [`MerkleizedBatch::get_node`](super::batch::MerkleizedBatch::get_node) does; a reader that finds
//! nothing there falls back to the base with [`read`]. [`replay`] applies the records the base has
//! not applied, oldest first, as [`Mem::apply_batch`](super::mem::Mem::apply_batch) does, writing
//! each overwrite with [`overwrite`].
//!
//! `verification/merkle` proves that reading a node through a batch over its base gives the node
//! the base holds after applying the batch, unless the base pruned it (the claim
//! `overlay_matches_apply` in `formal/claims.rs`). The file depends on nothing else in the crate,
//! so that `verification/merkle` can compile it unchanged and extract it to Lean with Aeneas. It uses plain integers, explicit matches and
//! loops, which Aeneas translates without hand-written models. The maps behind [`Record`] and
//! [`Store`] stay in `batch.rs` and `mem.rs`.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::manual_map)]

/// One batch's changes and the size before them.
pub(crate) trait Record<D: Copy> {
    /// Number of nodes before the changes.
    fn parent_size(&self) -> u64;

    /// The nodes the batch appends, from position [`Self::parent_size`] on.
    fn appended(&self) -> &[D];

    /// The digest the batch writes over the node at `pos`, below [`Self::parent_size`], if any.
    fn overwritten(&self, pos: u64) -> Option<D>;

    /// Write each overwrite of the batch onto `store` with [`overwrite`], in any order.
    fn write_overwrites<S: Store<D>>(&self, store: &mut S);
}

/// The nodes of a structure: those retained from position [`Self::boundary`] on, and the pinned
/// nodes below it.
pub(crate) trait Store<D: Copy> {
    /// Position of the first retained node.
    fn boundary(&self) -> u64;

    /// The retained node `index` positions after [`Self::boundary`], if retained.
    fn retained(&self, index: u64) -> Option<D>;

    /// Replace the retained node `index` positions after [`Self::boundary`].
    fn set_retained(&mut self, index: u64, digest: D);

    /// The pinned node at `pos`, if pinned.
    fn pinned(&self, pos: u64) -> Option<D>;

    /// Replace the pinned node at `pos`, if pinned.
    fn set_pinned(&mut self, pos: u64, digest: D);

    /// Retain `digests` after the last retained node.
    fn append(&mut self, digests: &[D]);
}

/// Number of nodes after `record`'s changes.
pub(crate) fn size<D: Copy, R: Record<D>>(record: &R) -> u64 {
    record.parent_size() + record.appended().len() as u64
}

/// What `record` says about the node at `pos`: `Some` if `record` decides it (the node it appends
/// there, `None` if `pos` is past its end, or the digest it writes over it), and `None` if the node
/// is older than `record` and `record` leaves it unchanged.
fn find<D: Copy, R: Record<D>>(record: &R, pos: u64) -> Option<Option<D>> {
    let parent_size = record.parent_size();
    if pos >= parent_size {
        let appended = record.appended();
        let index = pos - parent_size;
        if index < appended.len() as u64 {
            return Some(Some(appended[index as usize]));
        }
        return Some(None);
    }
    match record.overwritten(pos) {
        Some(digest) => Some(Some(digest)),
        None => None,
    }
}

/// The node at `pos` as the records `ancestors`, oldest first, and then `tip` leave it, or `None`
/// if none of them writes it.
pub(crate) fn resolve<D: Copy, R: Record<D>>(tip: &R, ancestors: &[R], pos: u64) -> Option<D> {
    if pos >= size(tip) {
        return None;
    }
    if let Some(found) = find(tip, pos) {
        return found;
    }
    let mut i = ancestors.len();
    while i > 0 {
        i -= 1;
        if let Some(found) = find(&ancestors[i], pos) {
            return found;
        }
    }
    None
}

/// The node of `store` at `pos`, if retained or pinned.
pub(crate) fn read<D: Copy, S: Store<D>>(store: &S, pos: u64) -> Option<D> {
    let boundary = store.boundary();
    if pos < boundary {
        store.pinned(pos)
    } else {
        store.retained(pos - boundary)
    }
}

/// Overwrite the node of `store` at `pos`, which may have been pruned since the batch carrying the
/// overwrite was merkleized. A pinned node takes the new digest so the root and the proofs of
/// retained leaves reflect it. Any other pruned node no longer contributes to either, so its digest
/// is discarded.
pub(crate) fn overwrite<D: Copy, S: Store<D>>(store: &mut S, pos: u64, digest: D) {
    let boundary = store.boundary();
    if pos >= boundary {
        store.set_retained(pos - boundary, digest);
    } else {
        store.set_pinned(pos, digest);
    }
}

/// Apply `record`'s changes to `store`: its overwrites, then its appended nodes.
fn apply<D: Copy, R: Record<D>, S: Store<D>>(store: &mut S, record: &R) {
    record.write_overwrites(store);
    store.append(record.appended());
}

/// Apply the records `ancestors[start..]`, oldest first, and then `tip` to `store`.
pub(crate) fn replay<D: Copy, R: Record<D>, S: Store<D>>(
    store: &mut S,
    ancestors: &[R],
    start: usize,
    tip: &R,
) {
    let mut i = start;
    while i < ancestors.len() {
        apply(store, &ancestors[i]);
        i += 1;
    }
    apply(store, tip);
}
