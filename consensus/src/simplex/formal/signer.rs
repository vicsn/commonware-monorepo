//! Round-local signer discipline.

use crate::signing::Signing;

pub(crate) mod model {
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

    use crate::signing::Signing;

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

    pub fn reserve<T, L>(state: &mut Signing<T, L>, request: Request) -> Outcome {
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
}

/// **Round-local signer discipline.** (Safety.) Each reservation preserves
/// earlier vote locks, only advances an unused lock to the matching vote,
/// and requires the proposal evidence appropriate for that vote. Therefore
/// arbitrary sequences cannot yield two notarize votes, two finalize votes,
/// both nullify and finalize, or a new notarize after nullify in the same round.
pub(crate) fn signer_discipline<T, L>(mut state: Signing<T, L>, request: model::Request) -> bool {
    use model::{Outcome, Request};

    let had_notarize = state.notarized;
    let had_nullify = state.decision.is_nullify();
    let had_finalize = state.decision.is_finalize();
    let verified = match &request {
        Request::Notarize { verified } => *verified,
        _ => false,
    };
    let ready_to_finalize = match &request {
        Request::Finalize {
            unequivocated,
            notarization,
            certified,
        } => *unequivocated && *notarization && *certified,
        _ => false,
    };

    match model::reserve(&mut state, request) {
        Outcome::Declined => {
            state.notarized == had_notarize
                && state.decision.is_nullify() == had_nullify
                && state.decision.is_finalize() == had_finalize
        }
        Outcome::Notarized => {
            verified
                && !had_notarize
                && !had_nullify
                && state.notarized
                && !state.decision.is_nullify()
                && state.decision.is_finalize() == had_finalize
        }
        Outcome::Nullified => {
            !had_nullify
                && !had_finalize
                && state.decision.is_nullify()
                && state.notarized == had_notarize
        }
        Outcome::Retried => {
            had_nullify && state.decision.is_nullify() && state.notarized == had_notarize
        }
        Outcome::Finalized => {
            ready_to_finalize
                && !had_nullify
                && !had_finalize
                && state.decision.is_finalize()
                && state.notarized == had_notarize
        }
    }
}

/// **Compatible vote sequences.** (Liveness.) Local reservations allow
/// notarize followed by nullify and retries, notarize followed by finalize,
/// and finalize without a preceding local notarize or verification. This
/// also permits a subsequent first notarize if verification completes. This
/// allows certified proposals to collect finalize votes from participants
/// who missed the original proposal.
pub(crate) fn permissive_signing() -> bool {
    use model::{Outcome, Request, reserve};

    let mut nullifying = Signing::<(), ()>::new();
    let mut notarizing = Signing::<(), ()>::new();
    let mut certifying = Signing::<(), ()>::new();
    matches!(
        reserve(&mut nullifying, Request::Notarize { verified: true }),
        Outcome::Notarized
    ) && matches!(
        reserve(&mut nullifying, Request::Nullify),
        Outcome::Nullified
    ) && matches!(reserve(&mut nullifying, Request::Nullify), Outcome::Retried)
        && matches!(
            reserve(&mut notarizing, Request::Notarize { verified: true }),
            Outcome::Notarized
        )
        && matches!(
            reserve(
                &mut notarizing,
                Request::Finalize {
                    unequivocated: true,
                    notarization: true,
                    certified: true,
                }
            ),
            Outcome::Finalized
        )
        && matches!(
            reserve(
                &mut certifying,
                Request::Finalize {
                    unequivocated: true,
                    notarization: true,
                    certified: true,
                }
            ),
            Outcome::Finalized
        )
        && matches!(
            reserve(&mut certifying, Request::Notarize { verified: true }),
            Outcome::Notarized
        )
}

/// **Finalize a different notarized proposal after replay.** (Liveness.)
/// When replay encounters the notarization first, a saved local notarize for
/// a different subject restores the one-vote lock while leaving the recovered
/// proposal available for finalization once certified. This preserves the
/// certified subject as the candidate even though the local vote was for
/// another subject. The caller supplies this replay ordering, a valid
/// notarization and positive certification.
pub(crate) fn finalize_other_notarized_subject(voted: u64, notarized: u64) -> bool {
    use crate::slot_core::Slot;

    if voted == notarized {
        return true;
    }

    let mut proposal = Slot::new();
    let mut signing = Signing::<(), ()>::new();
    proposal.update_certificate(&notarized);
    let restored = proposal.try_record_verified(voted);
    signing.replay_notarize();

    matches!(restored, Err(_))
        && signing.notarized
        && matches!(proposal.finalize_candidate(&mut signing, Some(&notarized), true), Some(subject) if *subject == notarized)
}

/// **Withhold finalization after observed equivocation.** (Safety.) A
/// conflicting notarization replaces the live round's locally notarized
/// proposal and records equivocation. Even if certification succeeds, the
/// signer cannot finalize the replacement in that round.
pub(crate) fn withhold_finalize_on_equivocation(voted: u64, notarized: u64) -> bool {
    use crate::slot_core::{Slot, Status};

    if voted == notarized {
        return true;
    }

    let mut proposal = Slot::new();
    let mut signing = Signing::<(), ()>::new();
    let _ = proposal.try_record_verified(voted);
    let reserved = proposal.notarize_candidate(&mut signing).is_some();
    proposal.update_certificate(&notarized);

    reserved
        && matches!(proposal.status(), Status::Equivocated)
        && proposal
            .finalize_candidate(&mut signing, Some(&notarized), true)
            .is_none()
}
