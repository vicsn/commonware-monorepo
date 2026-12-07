//! The claim about the floor walk. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.
//!
//! The claim runs a driver, [`drive`], that calls the methods of [`Walk`] as `any`'s batch does,
//! so it holds for every list of active updates, every stop point and every limit.

use super::harness::drive;
use terms::{ascends, at_least};

/// **The floor never passes an active update that the walk did not decide.** (Safety.) A walk from
/// `floor` toward `tip`, driven over the active updates `active`, ascending and all at or above
/// `floor`, as [`drive`] does until it exhausts the walk, a policy stops at the update with index
/// `stop` or `reach` returns `false`, leaves the floor in `floor..=tip`, no higher than its end,
/// and at or below every active update that it did not decide: those from index `decided` on. None
/// of the calls overflows. The walk rewrites each decided update at the tip or deletes its key, so
/// no active update lies below the floor. Replay from the floor, pruning and sync rely on this: a
/// floor past an active update that was not rewritten would prune the only copy of a live value.
/// Its hypotheses hold for every honest batch, and a `decide` that moved the floor past more than
/// its update, or limits that wrapped instead of saturating in `Walk::new`, would break it.
pub(crate) fn walk_keeps_floor(
    floor: u64,
    tip: u64,
    entries: usize,
    skips: u64,
    active: &[u64],
    stop: usize,
) -> bool {
    if floor > tip || !ascends(active, 0) || !at_least(active, 0, floor) {
        return true;
    }
    let (walk, decided) = drive(floor, tip, entries, skips, active, stop);
    floor <= walk.floor
        && walk.floor <= walk.end
        && walk.end <= tip
        && decided <= active.len()
        && at_least(active, decided, walk.floor)
}

/// What the claim is stated in. A nested module, so that only the claim is a function of
/// [`super::claims`].
pub(crate) mod terms {
    /// Whether the values from index `i` on are strictly ascending.
    pub(crate) fn ascends(values: &[u64], i: usize) -> bool {
        if i >= values.len() || values.len() - i == 1 {
            return true;
        }
        if values[i] >= values[i + 1] {
            return false;
        }
        ascends(values, i + 1)
    }

    /// Whether every value from index `i` on is at least `bound`.
    pub(crate) fn at_least(values: &[u64], i: usize, bound: u64) -> bool {
        if i >= values.len() {
            return true;
        }
        if values[i] < bound {
            return false;
        }
        at_least(values, i + 1, bound)
    }
}
