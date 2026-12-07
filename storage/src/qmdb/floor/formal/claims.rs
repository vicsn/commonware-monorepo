//! The claims about the floor walk. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.
//!
//! Each claim runs one method of [`Walk`] on any walk state whose fields satisfy the method's
//! precondition, so it holds for every state a driver can reach.

use super::Walk;

/// **Start.** (Safety.) A walk from `floor` toward `tip` starts at `floor`, with the given limits,
/// and ends in `floor..=tip`.
pub(crate) fn walk_starts(floor: u64, tip: u64, entries: usize, skips: u64) -> bool {
    if floor > tip {
        return true;
    }
    let walk = Walk::new(floor, tip, entries, skips);
    walk.floor == floor
        && floor <= walk.end
        && walk.end <= tip
        && walk.entries == entries
        && walk.skips == skips
}

/// **Reach.** (Safety.) Reaching the update at `loc`, at or above the floor and below the end,
/// moves the floor up to at most `loc`, and to `loc` exactly when `reach` returns `true` and the
/// update may be decided. It changes neither the end nor the entries.
pub(crate) fn reach_stops_at(floor: u64, end: u64, entries: usize, skips: u64, loc: u64) -> bool {
    if loc < floor || loc >= end {
        return true;
    }
    let mut walk = Walk {
        floor,
        end,
        entries,
        skips,
    };
    let reached = walk.reach(loc);
    floor <= walk.floor
        && walk.floor <= loc
        && reached == (walk.floor == loc)
        && walk.end == end
        && walk.entries == entries
}

/// **Decide.** (Safety.) Deciding the update at the floor, below the end, while entries remain,
/// moves the floor one past it, at most to the end, and spends one entry.
pub(crate) fn decide_passes_one(floor: u64, end: u64, entries: usize, skips: u64) -> bool {
    if entries == 0 || floor >= end {
        return true;
    }
    let mut walk = Walk {
        floor,
        end,
        entries,
        skips,
    };
    walk.decide();
    walk.floor == floor + 1 && walk.floor <= end && walk.end == end && walk.entries == entries - 1
}

/// **Exhaust.** (Safety.) Exhausting a walk whose floor is at or below its end moves the floor up
/// to at most the end, and changes neither the end nor the entries.
pub(crate) fn exhaust_within(floor: u64, end: u64, entries: usize, skips: u64) -> bool {
    if floor > end {
        return true;
    }
    let mut walk = Walk {
        floor,
        end,
        entries,
        skips,
    };
    walk.exhaust();
    floor <= walk.floor && walk.floor <= end && walk.end == end && walk.entries == entries
}
