use super::slot_core;
pub(crate) use super::slot_core::{Change, Status};
use crate::simplex::types::Proposal;
use commonware_cryptography::Digest;
use tracing::warn;

pub(crate) type Slot<D> = slot_core::Slot<Proposal<D>>;

impl<D: Digest> Slot<D> {
    /// Records a verified proposal if the slot is empty or holds that proposal.
    pub fn record_verified(&mut self, proposal: Proposal<D>) -> bool {
        let result = self.try_record_verified(proposal);
        self.report_verified_result(result)
    }

    pub(crate) fn report_verified_result(&self, result: Result<(), Proposal<D>>) -> bool {
        match result {
            Ok(()) => true,
            Err(proposal) => {
                // A certificate for a conflicting proposal may already hold the slot.
                // Leaving it in place supports Twins tests with duplicated validators.
                let existing = self
                    .proposal()
                    .expect("conflicting proposal must be recorded");
                warn!(
                    ?existing,
                    ?proposal,
                    "ignoring verified proposal because slot already populated"
                );
                false
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        simplex::types::Proposal,
        types::{Epoch, Round as Rnd, View},
    };
    use commonware_cryptography::sha256::Digest as Sha256Digest;

    #[test]
    fn request_build_behavior() {
        let mut slot = Slot::<Sha256Digest>::new();
        assert!(slot.should_build());
        assert!(slot.should_build());
        slot.set_building();
        assert!(!slot.should_build());
        slot.clear_request();
        assert!(slot.should_build());

        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(7), View::new(3));
        let proposal = Proposal::new(round, View::new(2), Sha256Digest::from([1u8; 32]));
        slot.record_verified(proposal);
        slot.clear_request();
        assert!(!slot.should_build());
    }

    #[test]
    fn records_proposal_with_flags() {
        let mut slot = Slot::<Sha256Digest>::new();
        assert!(slot.proposal().is_none());

        let round = Rnd::new(Epoch::new(9), View::new(1));
        let proposal = Proposal::new(round, View::new(0), Sha256Digest::from([2u8; 32]));
        assert!(slot.record_verified(proposal.clone()));

        match slot.proposal() {
            Some(stored) => assert_eq!(stored, &proposal),
            None => panic!("proposal missing after recording"),
        }
        assert_eq!(slot.status(), Status::Verified);
        assert!(!slot.should_build());
        assert!(!slot.request_verify());
    }

    #[test]
    fn replay_allows_existing_proposal() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(17), View::new(6));
        let proposal = Proposal::new(round, View::new(5), Sha256Digest::from([11u8; 32]));

        let other = Proposal::new(round, View::new(5), Sha256Digest::from([12u8; 32]));
        assert!(slot.record_verified(proposal.clone()));
        assert!(slot.record_verified(proposal.clone()));
        assert!(!slot.record_verified(other));

        assert!(!slot.should_build());
        assert_eq!(slot.status(), Status::Verified);
        assert_eq!(slot.proposal(), Some(&proposal));
    }

    #[test]
    fn update_preserves_status_when_equal() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(13), View::new(2));
        let proposal = Proposal::new(round, View::new(1), Sha256Digest::from([12u8; 32]));

        assert!(matches!(slot.update_vote(&proposal), Some(Change::New)));
        assert!(matches!(
            slot.update_certificate(&proposal),
            Change::Unchanged
        ));
        assert_eq!(slot.status(), Status::Unverified);

        assert!(slot.mark_verified());
        assert!(matches!(
            slot.update_certificate(&proposal),
            Change::Unchanged
        ));
        assert_eq!(slot.status(), Status::Verified);
    }

    #[test]
    fn certificate_then_vote_detects_equivocation() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(21), View::new(4));
        let proposal_a = Proposal::new(round, View::new(2), Sha256Digest::from([13u8; 32]));
        let proposal_b = Proposal::new(round, View::new(2), Sha256Digest::from([14u8; 32]));

        assert!(matches!(slot.update_certificate(&proposal_a), Change::New));
        let result = slot.update_vote(&proposal_b);
        match result {
            Some(Change::Equivocated { dropped, retained }) => {
                assert_eq!(retained, proposal_a);
                assert_eq!(dropped, proposal_b);
            }
            other => panic!("unexpected change: {other:?}"),
        }
        assert_eq!(slot.status(), Status::Equivocated);
        assert_eq!(slot.proposal(), Some(&proposal_a));
    }

    #[test]
    fn certificate_during_pending_propose_detects_equivocation() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(25), View::new(8));
        let compromised = Proposal::new(round, View::new(2), Sha256Digest::from([42u8; 32]));
        let honest = Proposal::new(round, View::new(2), Sha256Digest::from([15u8; 32]));

        assert!(slot.should_build());
        slot.set_building();
        assert!(!slot.should_build());

        // Compromised node produces a certificate before our local propose returns.
        assert!(matches!(slot.update_certificate(&compromised), Change::New));
        assert_eq!(slot.status(), Status::Unverified);
        assert_eq!(slot.proposal(), Some(&compromised));

        // Once we finally finish proposing our honest payload, the slot should just
        // ignore it (the equivocation was already detected when the certificate
        // arrived).
        slot.record_verified(honest);
        assert_eq!(slot.status(), Status::Unverified);
        assert_eq!(slot.proposal(), Some(&compromised));
    }

    #[test]
    fn certificate_during_pending_verify_detects_equivocation() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(26), View::new(9));
        let leader_proposal = Proposal::new(round, View::new(4), Sha256Digest::from([16u8; 32]));
        let conflicting = Proposal::new(round, View::new(4), Sha256Digest::from([99u8; 32]));

        assert!(matches!(
            slot.update_vote(&leader_proposal),
            Some(Change::New)
        ));
        assert_eq!(slot.status(), Status::Unverified);
        assert!(slot.request_verify());
        assert!(!slot.request_verify());

        let change = slot.update_certificate(&conflicting);
        match change {
            Change::Equivocated { dropped, retained } => {
                assert_eq!(dropped, leader_proposal);
                assert_eq!(retained, conflicting);
            }
            other => panic!("expected equivocation, got {other:?}"),
        }
        assert_eq!(slot.status(), Status::Equivocated);
        // Verifier completion arriving afterwards must be ignored.
        assert!(!slot.mark_verified());
        assert!(matches!(
            slot.update_certificate(&conflicting),
            Change::Unchanged
        ));
    }

    #[test]
    fn certificates_override_votes() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(21), View::new(4));
        let proposal_a = Proposal::new(round, View::new(2), Sha256Digest::from([15u8; 32]));
        let proposal_b = Proposal::new(round, View::new(2), Sha256Digest::from([16u8; 32]));

        assert!(matches!(slot.update_vote(&proposal_a), Some(Change::New)));
        match slot.update_certificate(&proposal_b) {
            Change::Equivocated { dropped, retained } => {
                assert_eq!(dropped, proposal_a);
                assert_eq!(retained, proposal_b);
            }
            other => panic!("certificate should override votes, got {other:?}"),
        }
        assert_eq!(slot.status(), Status::Equivocated);
        assert_eq!(slot.proposal(), Some(&proposal_b));
        assert!(!slot.should_build());
    }

    #[test]
    fn recovered_certificate_overrides_equivocated_vote() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(27), View::new(5));
        let ours = Proposal::new(round, View::new(4), Sha256Digest::from([19u8; 32]));
        let winner = Proposal::new(round, View::new(4), Sha256Digest::from([20u8; 32]));

        // Our own (replayed) vote holds the slot, then the leader's conflicting
        // proposal arrives as a vote: equivocation retains our proposal.
        assert!(matches!(slot.update_vote(&ours), Some(Change::New)));
        assert!(matches!(
            slot.update_vote(&winner),
            Some(Change::Equivocated { .. })
        ));
        assert_eq!(slot.proposal(), Some(&ours));

        // A certificate for the conflicting proposal is authoritative: the slot
        // must adopt it even though equivocation was already recorded.
        match slot.update_certificate(&winner) {
            Change::Equivocated { dropped, retained } => {
                assert_eq!(dropped, ours);
                assert_eq!(retained, winner);
            }
            other => panic!("expected equivocation override, got {other:?}"),
        }
        assert_eq!(slot.proposal(), Some(&winner));
        assert_eq!(slot.status(), Status::Equivocated);
    }

    #[test]
    fn certificate_does_not_clear_equivocated() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(25), View::new(7));
        let proposal_a = Proposal::new(round, View::new(3), Sha256Digest::from([17u8; 32]));
        let proposal_b = Proposal::new(round, View::new(3), Sha256Digest::from([18u8; 32]));

        assert!(matches!(slot.update_vote(&proposal_a), Some(Change::New)));
        assert!(matches!(
            slot.update_certificate(&proposal_b),
            Change::Equivocated { .. }
        ));
        assert!(matches!(
            slot.update_certificate(&proposal_b),
            Change::Unchanged
        ));
        assert_eq!(slot.status(), Status::Equivocated);

        // Votes stay suppressed once equivocation is recorded.
        assert!(slot.update_vote(&proposal_a).is_none());
        assert_eq!(slot.proposal(), Some(&proposal_b));
    }

    #[test]
    fn has_unequivocated_proposal_allows_recovered_unverified_and_blocks_equivocation() {
        let round = Rnd::new(Epoch::new(30), View::new(10));
        let proposal_a = Proposal::new(round, View::new(9), Sha256Digest::from([21u8; 32]));
        let proposal_b = Proposal::new(round, View::new(9), Sha256Digest::from([22u8; 32]));

        // Empty slots should not report a usable proposal.
        let mut slot = Slot::<Sha256Digest>::new();
        assert!(!slot.has_unequivocated_proposal());

        // Recovering a proposal from a certificate makes it available for finalize
        // gating even before the follower-side verify path runs.
        assert!(matches!(slot.update_certificate(&proposal_a), Change::New));
        assert!(slot.has_unequivocated_proposal());

        // A conflicting proposal immediately revokes that property.
        assert!(matches!(
            slot.update_vote(&proposal_b),
            Some(Change::Equivocated { .. })
        ));
        assert!(!slot.has_unequivocated_proposal());
    }

    #[test]
    fn record_verified_keeps_equivocated() {
        let mut slot = Slot::<Sha256Digest>::new();
        let round = Rnd::new(Epoch::new(31), View::new(8));
        let proposal_a = Proposal::new(round, View::new(7), Sha256Digest::from([23u8; 32]));
        let proposal_b = Proposal::new(round, View::new(7), Sha256Digest::from([24u8; 32]));

        // A conflicting vote records equivocation on the held proposal.
        assert!(matches!(slot.update_vote(&proposal_a), Some(Change::New)));
        assert!(matches!(
            slot.update_vote(&proposal_b),
            Some(Change::Equivocated { .. })
        ));

        // Confirming the held proposal as verified keeps the equivocation verdict.
        assert!(slot.record_verified(proposal_a.clone()));
        assert_eq!(slot.proposal(), Some(&proposal_a));
        assert_eq!(slot.status(), Status::Equivocated);
        assert!(!slot.should_build());
        assert!(!slot.should_verify());
    }
}
