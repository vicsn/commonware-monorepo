//! Drives production's [`Walk`] as a batch does, for the claim in [`super::super::claims`]. The
//! claim holds for every list of active updates and every stop point, so this needs little review.

use super::super::super::Walk;

/// The walk and the number of active updates it decided after a driver ran it over `active`, the
/// locations of the active updates in ascending order, as `any`'s batch does: reach each in
/// turn while entries remain, stop when a policy stops at the update with index `stop` or when
/// `reach` returns `false`, decide the rest, and exhaust the walk when no active update remains
/// below its end.
pub(crate) const fn drive(
    floor: u64,
    tip: u64,
    entries: usize,
    skips: u64,
    active: &[u64],
    stop: usize,
) -> (Walk, usize) {
    let mut walk = Walk::new(floor, tip, entries, skips);
    let mut decided = 0;
    let mut running = true;
    while running && walk.entries > 0 {
        if decided >= active.len() || active[decided] >= walk.end {
            walk.exhaust();
            running = false;
        } else if !walk.reach(active[decided]) {
            running = false;
        } else if decided == stop {
            running = false;
        } else {
            walk.decide();
            decided += 1;
        }
    }
    (walk, decided)
}
