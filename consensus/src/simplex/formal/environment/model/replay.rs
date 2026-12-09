//! Projection of a replayed journal onto a single local signer and view.
//!
//! The journal supplies authentic local entries of the configured epoch and
//! preserves synced records across a crash until their sections are pruned.
//! Consistent history contains no pair of local nullify and finalize votes in
//! one view. The projection keeps every matching local vote; certificate,
//! certification and other-view entries have no effect on these reservations.

use crate::signing::Signing;

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Entry {
    Notarize,
    Nullify,
    Finalize,
    Other,
}

pub(crate) fn replay(signing: &mut Signing<(), ()>, entry: Entry) {
    match entry {
        Entry::Notarize => signing.replay_notarize(),
        Entry::Nullify => signing.replay_nullify(),
        Entry::Finalize => signing.replay_finalize(),
        Entry::Other => {}
    }
}

use crate::{
    formal::claims::terms::Statement,
    recovery::{JournalWrites, above_finalized, retention_floor},
};

/// A crash after reservation and append. `anchor` is the highest durable
/// finalization before pruning (zero at genesis). `floor` is the configured
/// authenticated restart floor. `synced` selects the crash point relative
/// to the successful journal sync for the first vote.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Crash {
    pub view: u64,
    pub anchor: u64,
    pub retention: u64,
    pub floor: u64,
    pub synced: bool,
}

pub fn recovered_frontier(anchor: u64, floor: u64) -> u64 {
    if above_finalized(anchor, floor) {
        anchor
    } else {
        floor
    }
}

fn reserve(signing: &mut Signing<(), ()>, candidate: Statement) -> bool {
    // Give each candidate all the application, certificate, and ancestry
    // evidence needed to reach its signing reservation. The projection of
    // the production caller binds a successful reservation to this subject.
    match candidate {
        Statement::Notarize(_) => signing.reserve_notarize(true),
        Statement::Finalize(_) => signing.reserve_finalize(true, true, true),
        Statement::Nullify => signing.reserve_nullify().is_some(),
    }
}

pub fn exposes_pair(crash: &Crash, first: Statement, candidate: Statement) -> bool {
    let mut live = Signing::new();
    if !reserve(&mut live, first) {
        return false;
    }
    let mut writes = JournalWrites::new();
    writes.record_append(crash.view);
    if crash.synced {
        writes.record_sync();
    }
    if !writes.can_publish() {
        return false;
    }

    // The first vote was exposed. Replay it if present in the journal above
    // the configured floor. A surviving durable anchor seeds the finalized
    // view with the configured floor applied first.
    let mut recovered = Signing::new();
    if crash.view >= retention_floor(crash.anchor, crash.retention)
        && above_finalized(crash.view, crash.floor)
    {
        let entry = match first {
            Statement::Notarize(_) => Entry::Notarize,
            Statement::Finalize(_) => Entry::Finalize,
            Statement::Nullify => Entry::Nullify,
        };
        replay(&mut recovered, entry);
    }
    above_finalized(crash.view, recovered_frontier(crash.anchor, crash.floor))
        && reserve(&mut recovered, candidate)
}
