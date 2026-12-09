//! The batcher's inputs after sender admission and subject filtering.

use crate::collector_rules::{
    assemble_verified_quorum, has_quorum, ready_to_construct, skip_pending,
};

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

/// Whether a scheduled attempt returns a certificate given the scheme's
/// optimistic outcome and the verification-backed assembly contract.
pub fn produces_certificate(
    quorum: usize,
    verified: usize,
    pending: usize,
    valid_pending: usize,
    subject_known: bool,
    batchable: bool,
    optimistic_success: bool,
) -> bool {
    if !ready_to_construct(quorum, verified, pending, subject_known, || batchable) {
        return false;
    }
    let skip_pending = skip_pending(quorum, verified);
    let candidates = if skip_pending { 0 } else { pending };
    let newly_verified = if skip_pending { 0 } else { valid_pending };
    if has_quorum(quorum, verified, candidates) && optimistic_success {
        return true;
    }
    assemble_verified_quorum(quorum, verified, newly_verified, (), |()| ()).is_ok()
}
