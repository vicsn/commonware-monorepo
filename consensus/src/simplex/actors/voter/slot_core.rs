//! Proposal state and its transitions on votes and certificates.

use super::signing::Signing;

/// Proposal verification status within a round.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum Status {
    /// No proposal recorded.
    #[default]
    None,
    /// Proposal recorded, verification pending.
    Unverified,
    /// Proposal verified: built locally, restored from our own vote, or
    /// verified by the automaton.
    Verified,
    /// Conflicting proposals were observed for the round, suppressing our
    /// notarize and finalize votes.
    Equivocated,
}

/// Describes how a proposal slot changed after an update.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Change<P> {
    /// First proposal recorded for the round.
    New,
    /// Proposal matches the recorded one.
    Unchanged,
    /// Proposal conflicts with the recorded one. `retained` is what the slot
    /// now holds and `dropped` is the discarded proposal.
    Equivocated { dropped: P, retained: P },
}

/// Tracks proposal state, build/verify flags, and conflicts.
#[derive(Default)]
pub(crate) struct Slot<P> {
    proposal: Option<P>,
    status: Status,
    requested_build: bool,
    requested_verify: bool,
}

impl<P> Slot<P>
where
    P: Clone + PartialEq,
{
    pub const fn new() -> Self {
        Self {
            proposal: None,
            status: Status::None,
            requested_build: false,
            requested_verify: false,
        }
    }

    pub const fn proposal(&self) -> Option<&P> {
        self.proposal.as_ref()
    }

    pub const fn status(&self) -> Status {
        self.status
    }

    /// Returns whether the slot contains a concrete proposal and no equivocation.
    pub fn has_unequivocated_proposal(&self) -> bool {
        self.proposal.is_some() && !matches!(self.status, Status::Equivocated)
    }

    /// Returns the proposal to notarize after reserving the vote.
    pub(crate) const fn notarize_candidate<T, L>(&self, signing: &mut Signing<T, L>) -> Option<&P> {
        if !signing.reserve_notarize(matches!(self.status(), Status::Verified)) {
            return None;
        }
        self.proposal()
    }

    /// Returns the proposal to finalize after reserving the vote.
    pub(crate) fn finalize_candidate<'a, T, L>(
        &self,
        signing: &mut Signing<T, L>,
        notarized_proposal: Option<&'a P>,
        certified: bool,
    ) -> Option<&'a P> {
        if !signing.reserve_finalize(
            self.has_unequivocated_proposal(),
            notarized_proposal.is_some(),
            certified,
        ) {
            return None;
        }
        notarized_proposal
    }

    pub const fn should_build(&self) -> bool {
        !self.requested_build && self.proposal.is_none()
    }

    pub const fn set_building(&mut self) {
        self.requested_build = true;
    }

    /// Clears the build request.
    pub const fn clear_request(&mut self) {
        self.requested_build = false;
    }

    /// Returns whether verification has yet to be requested for this slot.
    ///
    /// Unlike [`Self::should_build`], this does not test for an absent
    /// proposal: verification is driven by a proposal the caller already
    /// holds, whereas building is what produces one.
    pub const fn should_verify(&self) -> bool {
        !self.requested_verify
    }

    /// Records a verified proposal or returns a conflicting candidate.
    /// The recorded proposal and status remain authoritative on conflict.
    pub(crate) fn try_record_verified(&mut self, proposal: P) -> Result<(), P> {
        match &self.proposal {
            Some(existing) if P::eq(existing, &proposal) => {}
            Some(_) => return Err(proposal),
            None => self.proposal = Some(proposal),
        }

        // The verdict is settled, so no build or verification request is needed.
        if !matches!(self.status, Status::Equivocated) {
            self.status = Status::Verified;
        }
        self.requested_build = true;
        self.requested_verify = true;
        Ok(())
    }

    /// Restores the local notarize lock and the verification of its subject.
    ///
    /// The lock is restored even if a conflicting certificate holds the slot.
    pub(crate) fn replay_notarize<T, L>(
        &mut self,
        signing: &mut Signing<T, L>,
        proposal: P,
    ) -> Result<(), P> {
        let restored = self.try_record_verified(proposal);
        signing.replay_notarize();
        restored
    }

    pub const fn request_verify(&mut self) -> bool {
        if self.requested_verify {
            return false;
        }
        self.requested_verify = true;
        true
    }

    pub fn mark_verified(&mut self) -> bool {
        if self.status != Status::Unverified {
            return false;
        }
        self.status = Status::Verified;
        true
    }

    /// Records a proposal observed via a vote.
    ///
    /// A conflicting vote never replaces the recorded proposal, but marks the
    /// slot [Status::Equivocated]. Once equivocation is recorded, votes are
    /// ignored entirely (returning `None`), even if they target the recorded
    /// payload.
    pub fn update_vote(&mut self, proposal: &P) -> Option<Change<P>> {
        if self.status == Status::Equivocated {
            return None;
        }
        Some(match &self.proposal {
            None => {
                self.proposal = Some(proposal.clone());
                self.status = Status::Unverified;
                Change::New
            }
            Some(existing) if P::eq(existing, proposal) => Change::Unchanged,
            Some(existing) => {
                let retained = existing.clone();
                self.status = Status::Equivocated;
                Change::Equivocated {
                    dropped: proposal.clone(),
                    retained,
                }
            }
        })
    }

    /// Records a proposal recovered from a certificate.
    ///
    /// Certificates are authoritative: a conflicting certificate replaces the
    /// recorded proposal, even after equivocation was recorded, and marks the
    /// slot [Status::Equivocated]. Recovered certificates authenticate the
    /// proposal but do not confer verification status (which may require
    /// ensuring additional data is available).
    pub fn update_certificate(&mut self, proposal: &P) -> Change<P> {
        match &self.proposal {
            None => {
                self.proposal = Some(proposal.clone());
                self.status = Status::Unverified;
                Change::New
            }
            Some(existing) if P::eq(existing, proposal) => Change::Unchanged,
            Some(existing) => {
                let dropped = existing.clone();
                self.proposal = Some(proposal.clone());
                self.requested_build = true;
                self.requested_verify = true;
                self.status = Status::Equivocated;
                Change::Equivocated {
                    dropped,
                    retained: proposal.clone(),
                }
            }
        }
    }
}
