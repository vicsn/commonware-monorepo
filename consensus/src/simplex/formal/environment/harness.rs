//! The driver supplies facts collected by the voter before attempting a
//! reservation. In production, the round obtains these facts from its
//! proposal slot, its stored notarization, and the application's
//! certification verdict. In particular, the production slot supplies the
//! proposal for both eligibility and signing in the same synchronous call.
//!
//! Requests represent a single local signer and a single (epoch, view).
//! The caller handles current-view/lookahead admission, parent binding,
//! same-term coverage, and journal replay separately. A reservation may
//! be consumed without a signature if this instance has no signing key.

use crate::{
    signing::{Decision, Signing},
    slot_core::Slot,
};

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Request {
    Notarize {
        verified: bool,
    },
    Nullify,
    Finalize {
        unequivocated: bool,
        notarization: bool,
        certified: bool,
    },
}

pub enum Outcome {
    Declined,
    Notarized,
    Nullified,
    Retried,
    Finalized,
}

pub(crate) fn reserve<T, L>(state: &mut Signing<T, L>, request: Request) -> Outcome {
    match request {
        Request::Notarize { verified } => {
            if state.reserve_notarize(verified) {
                Outcome::Notarized
            } else {
                Outcome::Declined
            }
        }
        Request::Nullify => match state.reserve_nullify() {
            None => Outcome::Declined,
            Some(false) => Outcome::Nullified,
            Some(true) => Outcome::Retried,
        },
        Request::Finalize {
            unequivocated,
            notarization,
            certified,
        } => {
            if state.reserve_finalize(unequivocated, notarization, certified) {
                Outcome::Finalized
            } else {
                Outcome::Declined
            }
        }
    }
}

/// Copy a replay input while preserving the occupancy of its timer fields.
pub(crate) fn copy_signing(state: &Signing<(), ()>) -> Signing<(), ()> {
    let decision = match &state.decision {
        Decision::Pending {
            leader,
            certification,
            latch,
        } => Decision::Pending {
            leader: *leader,
            certification: *certification,
            latch: *latch,
        },
        Decision::Nullify { retry } => Decision::Nullify { retry: *retry },
        Decision::Finalize => Decision::Finalize,
    };
    Signing {
        decision,
        notarized: state.notarized,
    }
}

/// Drives the proposal slot once its parent binding and application verdict
/// are established. The caller has already matched the authenticated subject.
pub(crate) fn notarize_verified(signing: &mut Signing<(), ()>, local: bool) -> bool {
    let mut slot = Slot::new();
    if local {
        if let Err(()) = slot.try_record_verified(()) {
            return false;
        }
    } else {
        slot.update_vote(&());
        if !slot.mark_verified() {
            return false;
        }
    }
    slot.notarize_candidate(signing).is_some()
}

/// Reads the projection of the local timeout index onto one known vote.
pub(crate) fn blocking_timeout(
    term_start: u64,
    view: u64,
    finalized: u64,
    recorded: Option<u64>,
) -> Option<u64> {
    crate::finality::blocking_nullify(term_start, view, finalized, |start, end| match recorded {
        Some(vote) if start <= vote && vote < end => Some(vote),
        _ => None,
    })
}
