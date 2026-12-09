//! The batcher's inputs after sender admission and subject filtering.

use crate::collector_rules::{Construction, construct, prepare_pending, ready_to_construct};

/// Each slot in the delivery transcript belongs to one participant in the
/// ordered committee. The slot records the vote retained for that signer in
/// this phase when the collector is scheduled.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Delivery {
    Absent,
    Verified,
    PendingValid,
    PendingInvalid,
}

pub struct Votes {
    pub verified: usize,
    pub pending: usize,
    pub valid_pending: usize,
}

pub fn collect(deliveries: &[Delivery]) -> Votes {
    let mut votes = Votes {
        verified: 0,
        pending: 0,
        valid_pending: 0,
    };
    let mut i = 0;
    while i < deliveries.len() {
        match deliveries[i] {
            Delivery::Absent => {}
            Delivery::Verified => votes.verified += 1,
            Delivery::PendingValid => {
                votes.pending += 1;
                votes.valid_pending += 1;
            }
            Delivery::PendingInvalid => votes.pending += 1,
        }
        i += 1;
    }
    votes
}

/// Evidence that the scheme returned a certificate for the supplied subject.
pub struct Certificate;

/// Drives the production assembly worker with the scheme contract. Pending
/// input records how many of the supplied attestations the scheme must verify.
pub fn attempt(
    quorum: usize,
    verified: usize,
    pending: usize,
    valid_pending: usize,
    subject_known: bool,
    batchable: bool,
    optimistic_success: bool,
) -> Option<Certificate> {
    if !ready_to_construct(quorum, verified, pending, subject_known, || batchable) {
        return None;
    }
    let pending = prepare_pending(quorum, verified, (pending, valid_pending), |_| (0, 0));
    match construct(
        quorum,
        pending,
        verified,
        |verified, pending| (*verified, pending.0),
        |optimistic, (_, valid), _| {
            if optimistic && optimistic_success {
                Ok(Certificate)
            } else {
                Err((valid, ()))
            }
        },
        |valid| *valid,
        |_, _| Certificate,
    ) {
        Construction::Optimistic(certificate)
        | Construction::Verified {
            result: Ok(certificate),
            ..
        } => Some(certificate),
        Construction::Verified { result: Err(_), .. } => None,
    }
}
