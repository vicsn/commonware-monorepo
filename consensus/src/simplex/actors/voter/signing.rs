//! Round-local vote reservations and the associated deadline state.

/// Our nullify or finalize vote for a round, and the round-local timeouts
/// that can still fire.
///
/// No honest participant votes both nullify and finalize in a single view (see
/// the same-term vote safety rule). Neither
/// vote is retracted, so a round never returns to [`Decision::Pending`].
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) enum Decision<T, L> {
    /// Neither vote broadcast. The leader and certification deadlines are
    /// armed on view entry. `Round::next_timeout` ignores the leader deadline
    /// once a proposal is known (which can happen before view entry) and the
    /// certification deadline once certified. The latch holds the first
    /// explicit timeout, which can precede view entry and never moves.
    Pending {
        leader: Option<T>,
        certification: Option<T>,
        latch: Option<L>,
    },
    /// Nullify vote broadcast. Only the retry deadline can fire, and
    /// `Round::next_timeout` schedules it on the first poll after each vote.
    Nullify { retry: Option<T> },
    /// Finalize vote broadcast. No round-local timeout can fire.
    Finalize,
}

impl<T, L> Decision<T, L> {
    /// Returns true if neither vote was broadcast.
    pub(crate) const fn is_pending(&self) -> bool {
        matches!(self, Self::Pending { .. })
    }

    /// Returns true if we broadcast a nullify vote.
    pub(crate) const fn is_nullify(&self) -> bool {
        matches!(self, Self::Nullify { .. })
    }

    /// Returns true if we broadcast a finalize vote.
    pub(crate) const fn is_finalize(&self) -> bool {
        matches!(self, Self::Finalize)
    }
}

/// Tracks the votes reserved for signing in a single round.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Signing<T, L> {
    pub(crate) decision: Decision<T, L>,
    pub(crate) notarized: bool,
}

impl<T, L> Signing<T, L> {
    pub(crate) const fn new() -> Self {
        Self {
            decision: Decision::Pending {
                leader: None,
                certification: None,
                latch: None,
            },
            notarized: false,
        }
    }

    /// A verified proposal remains eligible after an observed notarization.
    pub(crate) const fn can_notarize(&self, verified: bool) -> bool {
        !self.notarized && !self.decision.is_nullify() && verified
    }

    /// Reserves the round's single notarize vote when eligible.
    pub(crate) const fn reserve_notarize(&mut self, verified: bool) -> bool {
        if !self.can_notarize(verified) {
            return false;
        }
        self.notarized = true;
        true
    }

    /// Reserves a nullify vote and reports whether it is a retry.
    pub(crate) fn reserve_nullify(&mut self) -> Option<bool> {
        if self.decision.is_finalize() {
            return None;
        }
        let retry = self.decision.is_nullify();
        self.decision = Decision::Nullify { retry: None };
        Some(retry)
    }

    /// Reserves the round's single finalize vote.
    ///
    /// Certification on an unequivocated notarized proposal suffices even
    /// when this signer never verified or voted to notarize it.
    pub(crate) fn reserve_finalize(
        &mut self,
        unequivocated: bool,
        notarization: bool,
        certified: bool,
    ) -> bool {
        if !self.decision.is_pending() || !unequivocated || !notarization || !certified {
            return false;
        }
        self.decision = Decision::Finalize;
        true
    }

    /// Restores the notarize reservation from a local journal entry.
    pub(crate) const fn replay_notarize(&mut self) {
        self.notarized = true;
    }

    /// Restores the nullify reservation from a local journal entry.
    pub(crate) fn replay_nullify(&mut self) {
        assert!(
            !self.decision.is_finalize(),
            "replayed nullify conflicts with local finalize"
        );
        self.decision = Decision::Nullify { retry: None };
    }

    /// Restores the finalize reservation from a local journal entry.
    pub(crate) fn replay_finalize(&mut self) {
        assert!(
            !self.decision.is_nullify(),
            "replayed finalize conflicts with local nullify"
        );
        self.decision = Decision::Finalize;
    }
}
