//! Conditional progress in one scheduled certificate-collection attempt.

pub mod model;

use model::{Delivery, collect, produces_certificate};

/// **Conditional collector progress.** (Liveness.) An incomplete phase driven
/// with a positive quorum of matching, valid votes produces a certificate,
/// even if invalid votes cause optimistic assembly to fall back to individual
/// attestation verification.
///
/// The delivery transcript has one slot per signer. It records the votes
/// retained after admission and subject filtering at the start of a scheduled,
/// uncancelled attempt. `subject_known` means the proposal is selected for
/// notarizes and finalizes, or the round is known for nullifies. Without a
/// selected proposal, a coherent, fully preverified quorum is required.
/// The scheme returns the valid pending votes on fallback and can assemble a
/// verification-backed quorum. `optimistic_success` is arbitrary.
///
/// An invalid attestation racing honest ones cannot prevent an attempt from
/// producing a certificate once the collector has a quorum of valid votes.
pub fn conditional_collector_progress(
    quorum: usize,
    deliveries: &[Delivery],
    subject_known: bool,
    batchable: bool,
    optimistic_success: bool,
) -> bool {
    let votes = collect(deliveries);
    if quorum == 0
        || (!subject_known && votes.verified < quorum)
        || votes.valid_pending < quorum.saturating_sub(votes.verified)
    {
        return true;
    }
    produces_certificate(
        quorum,
        votes.verified,
        votes.pending,
        votes.valid_pending,
        subject_known,
        batchable,
        optimistic_success,
    )
}

#[cfg(test)]
mod tests {
    use super::model::{Delivery, collect, produces_certificate};

    #[test]
    fn invalid_pending_vote_triggers_fallback_with_valid_quorum() {
        let rows = [
            Delivery::Verified,
            Delivery::PendingValid,
            Delivery::PendingInvalid,
            Delivery::PendingValid,
        ];
        let votes = collect(&rows);
        assert_eq!(
            (votes.verified, votes.pending, votes.valid_pending),
            (1, 3, 2)
        );
        assert!(produces_certificate(
            3,
            votes.verified,
            votes.pending,
            votes.valid_pending,
            true,
            true,
            false
        ));
        assert!(!produces_certificate(
            4,
            votes.verified,
            votes.pending,
            votes.valid_pending,
            true,
            true,
            false
        ));
    }
}
