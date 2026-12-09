//! Durability and restart safety for a local Simplex voter.
//!
//! The actor appends every first local vote before staging publication, calls
//! the guard only with its live journal attached, and clears pending writes
//! only after successful section sync. A retry of an already reserved nullify
//! can reuse its durable entry. The model treats a successful sync as durable,
//! a failed I/O operation as fatal, and assumes that section replay preserves
//! every unpruned synced entry. A configured finalized floor is an authenticated
//! finalization of the same epoch. It is applied before replay and persisted
//! before the actor starts processing live events unless a durable replay
//! finalization already covers it.

pub(crate) mod model;

use crate::{recovery::JournalWrites, signing::Signing};
use model::{Entry, replay};

/// **Publication waits for sync.** (Safety.) A freshly appended vote cannot
/// pass the publication guard before its journal section is synced.
pub fn publication_waits_for_sync(view: u64) -> bool {
    let mut writes = JournalWrites::new();
    writes.record_append(view);
    !writes.can_publish()
}

/// **Sync releases publication.** (Liveness.) The successful sync of the
/// vote's section clears the publication guard for that iteration.
pub fn sync_releases_publication(view: u64) -> bool {
    let mut writes = JournalWrites::new();
    writes.record_append(view);
    if let Some(section) = writes.section() {
        if section != view {
            return false;
        }
        writes.record_sync();
        writes.can_publish()
    } else {
        false
    }
}

/// **Pruning leaves a durable anchor.** (Safety.) A journal section lost to
/// retention cannot be above the view of the durable finalization that
/// justified pruning. The anchor's own section survives this prune.
pub fn pruning_preserves_anchor(vote: u64, finalized: u64, retention: u64) -> bool {
    let floor = crate::recovery::retention_floor(finalized, retention);
    floor <= finalized && (vote >= floor || !crate::recovery::above_finalized(vote, finalized))
}

/// **Recovery retires skipped votes.** (Safety.) If replay skips a vote
/// beneath the configured floor, the signing fence still forbids fresh
/// votes in its view. The authenticated floor must be applied before replay
/// and the finalized frontier must advance monotonically.
pub fn skipped_vote_stays_retired(vote: u64, floor: u64, finalized: u64) -> bool {
    if finalized < floor || crate::recovery::above_finalized(vote, floor) {
        return true;
    }
    !crate::recovery::above_finalized(vote, finalized)
}

/// **Recovery cannot roll back a durable anchor.** (Safety.) Startup may skip
/// reading a finalization only if the configured floor already covers it.
/// If the recovered finalization is relied on to omit persisting the
/// configured floor, it covers that floor.
pub fn durable_anchor_survives_floor(anchor: u64, floor: u64) -> bool {
    let recovered = model::recovered_frontier(anchor, floor);
    let durable = if crate::recovery::anchors_floor(anchor, floor) {
        anchor
    } else {
        floor
    };
    recovered >= anchor && recovered >= floor && durable >= anchor && durable >= floor
}

/// **Replay preserves signing reservations.** (Safety.) Each replayed local
/// vote restores its signing reservation and preserves reservations from
/// earlier entries in either order. Duplicate notarize and finalize votes,
/// notarize after nullify, and either order of a finalize/nullify conflict are
/// blocked even when all external signing prerequisites hold. A nullify with
/// an existing reservation can only be retried for the same view.
pub fn replay_preserves_signing_reservations(mut signing: Signing<(), ()>, entry: Entry) -> bool {
    let notarized = signing.notarized || matches!(entry, Entry::Notarize);
    let nullified = signing.decision.is_nullify() || matches!(entry, Entry::Nullify);
    let finalized = signing.decision.is_finalize() || matches!(entry, Entry::Finalize);
    // Compatible histories are a premise, since production replay panics on
    // a local nullify/finalize conflict.
    if nullified && finalized {
        return true;
    }

    replay(&mut signing, entry);
    if (notarized && !signing.notarized)
        || (nullified && !signing.decision.is_nullify())
        || (finalized && !signing.decision.is_finalize())
    {
        return false;
    }
    if (notarized || nullified) && signing.reserve_notarize(true) {
        return false;
    }
    if (nullified || finalized) && signing.reserve_finalize(true, true, true) {
        return false;
    }
    if nullified {
        matches!(signing.reserve_nullify(), Some(true))
    } else if finalized {
        signing.reserve_nullify().is_none()
    } else {
        true
    }
}

/// **A crash preserves vote discipline.** (Safety.) Once a local vote is
/// exposed, a crash cannot reopen eligibility for a competing proposal in
/// that vote class or allow a finalize/nullify conflict. A retired view is
/// fenced even if its vote record is pruned or skipped. Above the recovered
/// frontier the synced record restores the signing reservation.
pub fn crash_preserves_vote_discipline(
    crash: &model::Crash,
    first: crate::formal::statement::Statement,
    candidate: crate::formal::statement::Statement,
) -> bool {
    use crate::formal::statement::{Statement, incompatible};

    let forbidden = incompatible(first, candidate)
        || matches!(
            (first, candidate),
            (Statement::Nullify, Statement::Notarize(_))
        );
    !forbidden || !model::exposes_pair(crash, first, candidate)
}
