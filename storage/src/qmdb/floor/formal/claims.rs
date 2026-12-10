//! The claim about the floor walk. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.
//!
//! The claim runs a driver, [`drive`], that calls the methods of [`Walk`] as `any`'s batch does,
//! so it holds for every list of active updates, every stop point and every limit.
//!
//! [`Walk`]: super::super::Walk

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::environment::harness::drive;
use terms::ascends;

/// **The floor never passes an active update that the walk did not decide.** (Safety.) A walk from
/// `floor` toward `tip`, driven over the active updates `active`, ascending and all at or above
/// `floor`, as [`drive`] does until it exhausts the walk, a policy stops at the update with index
/// `stop` or `reach` returns `false`, leaves the floor in `floor..=tip`, no higher than its end,
/// and at or below every active update that it did not decide: those from index `decided` on, of
/// which the one at `decided` is the lowest. None of the calls overflows. The walk rewrites each
/// decided update at the tip or deletes its key, so no active update lies below the floor. Replay
/// from the floor, pruning and sync rely on this: a floor past an active update that was not
/// rewritten would prune the only copy of a live value.
/// Its hypotheses hold for every honest batch, and a `decide` that moved the floor past more than
/// its update, or limits that wrapped instead of saturating in `Walk::new`, would break it.
/// Depends 58% on trusted code (statement 29%, assumptions 0%, plumbing 29%) of 80 lines.
pub(crate) fn walk_keeps_floor(input: &inputs::WalkKeepsFloor) -> bool {
    let floor = input.floor;
    let tip = input.tip;
    let active: &[u64] = &input.active;
    if floor > tip || !ascends(active, 0) || (!active.is_empty() && active[0] < floor) {
        return true;
    }
    let (walk, decided) = drive(floor, tip, input.entries, input.skips, active, input.stop);
    floor <= walk.floor
        && walk.floor <= walk.end
        && walk.end <= tip
        && decided <= active.len()
        && (decided == active.len() || active[decided] >= walk.floor)
}
