//! Projection of a replayed journal onto a single local signer and view.
//!
//! The journal supplies authentic local entries of the configured epoch and
//! preserves synced records across a crash until their sections are pruned.
//! Consistent history contains no pair of local nullify and finalize votes in
//! one view. The projection keeps every matching local vote; certificate,
//! certification and other-view entries have no effect on these reservations.

use crate::{
    formal::claims::terms::Statement,
    recovery::{JournalWrites, above_finalized, retention_floor},
    signing::Signing,
    slot_core::Slot,
};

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

/// Drive certificate-first recovery, or a live round with no earlier local
/// proposal, and return the subject selected for signing.
pub(super) fn finalize_from_certificate(
    signing: &mut Signing<(), ()>,
    certificate: u64,
    certified: bool,
    replayed_notarize: Option<u64>,
) -> Option<u64> {
    let mut slot = Slot::new();
    slot.update_certificate(&certificate);
    if let Some(voted) = replayed_notarize {
        let _ = slot.replay_notarize(signing, voted);
    }
    slot.finalize_candidate(signing, Some(&certificate), certified)
        .copied()
}

/// Project an otherwise eligible request at one round. The proposal or
/// notarization is supplied as evidence, and the vote comes from the value
/// selected by the same slot methods used by the live Round.
fn issue(signing: &mut Signing<(), ()>, request: Statement) -> Option<Statement> {
    match request {
        Statement::Notarize(proposal) => {
            let mut slot = Slot::new();
            let _ = slot.try_record_verified(proposal);
            let selected = slot.notarize_candidate(signing)?;
            Some(Statement::Notarize(*selected))
        }
        Statement::Finalize(certificate) => {
            let selected = finalize_from_certificate(signing, certificate, true, None)?;
            Some(Statement::Finalize(selected))
        }
        Statement::Nullify => {
            signing.reserve_nullify()?;
            Some(Statement::Nullify)
        }
    }
}

fn matches_vote(vote: Statement, requested: Statement) -> bool {
    match (vote, requested) {
        (Statement::Notarize(a), Statement::Notarize(b))
        | (Statement::Finalize(a), Statement::Finalize(b)) => a == b,
        (Statement::Nullify, Statement::Nullify) => true,
        _ => false,
    }
}

pub(super) fn issues(signing: &mut Signing<(), ()>, request: Statement) -> bool {
    match issue(signing, request) {
        Some(vote) => matches_vote(vote, request),
        None => false,
    }
}

pub fn exposes_pair(crash: &Crash, first: Statement, candidate: Statement) -> bool {
    let mut live = Signing::new();
    let Some(issued) = issue(&mut live, first) else {
        return false;
    };
    if !matches_vote(issued, first) {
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
        match issued {
            Statement::Notarize(proposal) => {
                let mut slot = Slot::new();
                let _ = slot.replay_notarize(&mut recovered, proposal);
            }
            Statement::Finalize(_) => recovered.replay_finalize(),
            Statement::Nullify => recovered.replay_nullify(),
        }
    }
    // Grant any proposal and certificate events needed to reach the later
    // attempt. They may change slot evidence but cannot reopen a vote lock.
    above_finalized(crash.view, recovered_frontier(crash.anchor, crash.floor))
        && issues(&mut recovered, candidate)
}
