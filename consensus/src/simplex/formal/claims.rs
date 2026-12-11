//! Executable statements about the Simplex voter and batcher.

use self::terms::{Statement, incompatible};
use super::environment::{
    harness::{self, copy_signing},
    model::{ancestry, collector, history, quorum, replay, stable_term},
};
use crate::{
    finality,
    recovery::JournalWrites,
    signing::Signing,
    threshold::{max_faults_3f1, quorum_size},
};

#[path = "claims/inputs.rs"]
pub mod inputs;
#[path = "claims/terms.rs"]
pub mod terms;

/// **Round-local signer discipline.** (Safety.) The reservation requested by `input` preserves
/// earlier vote locks, only advances an unused lock to the matching vote,
/// and requires the proposal evidence appropriate for that vote. Therefore
/// arbitrary sequences cannot yield two notarize votes, two finalize votes,
/// both nullify and finalize, or a new notarize after nullify in the same round.
/// Depends 67% on trusted code (statement 44%, assumptions 0%, plumbing 23%) of 119 lines.
pub fn signer_discipline<T, L>(input: inputs::SignerDiscipline<T, L>) -> bool {
    let mut state = input.state;
    let request = input.request;
    use harness::{Outcome, Request};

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

    match harness::reserve(&mut state, request) {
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
/// Depends 59% on trusted code (statement 37%, assumptions 0%, plumbing 22%) of 121 lines.
pub fn permissive_signing(_input: &inputs::PermissiveSigning) -> bool {
    use harness::{Outcome, Request, reserve};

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
/// When replay encounters the notarization in `input` first, a saved local notarize for
/// a different subject restores the one-vote lock while leaving the recovered
/// proposal available for finalization once certified. This preserves the
/// certified subject as the candidate even though the local vote was for
/// another subject. The caller supplies this replay ordering, a valid
/// notarization and positive certification.
/// Depends 15% on trusted code (statement 15%, assumptions 0%, plumbing 0%) of 117 lines.
pub fn finalize_other_notarized_subject(input: &inputs::FinalizeOtherNotarizedSubject) -> bool {
    let voted = input.voted;
    let notarized = input.notarized;
    use crate::slot_core::Slot;

    if voted == notarized {
        return true;
    }

    let mut proposal = Slot::new();
    let mut signing = Signing::<(), ()>::new();
    proposal.update_certificate(&notarized);
    let restored = proposal.replay_notarize(&mut signing, voted);

    matches!(restored, Err(_))
        && signing.notarized
        && matches!(proposal.finalize_candidate(&mut signing, Some(&notarized), true), Some(subject) if *subject == notarized)
}

/// **Live and replayed votes bind their subjects.** (Safety and liveness.)
/// With a verified proposal and a free lock, notarize selects that proposal.
/// With certification, finalize selects the notarization's subject. Replaying
/// a notarize on an empty slot restores its verified proposal and prevents
/// signing another notarize. It leaves finalization bound to its notarization,
/// including when the journaled vote has a different subject.
/// Depends 24% on trusted code (statement 24%, assumptions 0%, plumbing 0%) of 137 lines.
pub fn vote_subjects_follow_round_evidence(
    input: &inputs::VoteSubjectsFollowRoundEvidence,
) -> bool {
    use crate::slot_core::{Slot, Status};

    let voted = input.voted;
    let notarized = input.notarized;
    let mut live = Slot::new();
    let mut signing = Signing::<(), ()>::new();
    let _ = live.try_record_verified(voted);
    let live_notarize = live.notarize_candidate(&mut signing).copied();
    let live_finalize = live
        .finalize_candidate(&mut signing, Some(&notarized), true)
        .copied();

    let mut recovered = Slot::new();
    let mut signing = Signing::<(), ()>::new();
    let _ = recovered.replay_notarize(&mut signing, voted);
    let restored_subject = recovered.proposal().copied();
    let duplicate = recovered.notarize_candidate(&mut signing).is_some();

    // Even with an independently supplied slot proposal, the round-local
    // selector must return the notarization's subject, never the slot's.
    let recovered_finalize = recovered
        .finalize_candidate(&mut signing, Some(&notarized), true)
        .copied();
    live_notarize == Some(voted)
        && live_finalize == Some(notarized)
        && recovered.status() == Status::Verified
        && restored_subject == Some(voted)
        && !duplicate
        && recovered_finalize == Some(notarized)
}

/// **Withhold finalization after observed equivocation.** (Safety.) A
/// conflicting notarization in `input` replaces the live round's locally notarized
/// proposal and records equivocation. Even if certification succeeds, the
/// signer cannot finalize the replacement in that round.
/// Depends 16% on trusted code (statement 16%, assumptions 0%, plumbing 0%) of 133 lines.
pub fn withhold_finalize_on_equivocation(input: &inputs::WithholdFinalizeOnEquivocation) -> bool {
    let voted = input.voted;
    let notarized = input.notarized;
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

/// **Publication waits for sync.** (Safety.) A freshly appended vote for `input.view` cannot
/// pass the publication guard before its journal section is synced.
/// Depends 29% on trusted code (statement 29%, assumptions 0%, plumbing 0%) of 21 lines.
pub fn publication_waits_for_sync(input: &inputs::PublicationWaitsForSync) -> bool {
    let view = input.view;
    let mut writes = JournalWrites::new();
    writes.record_append(view);
    !writes.can_publish()
}

/// **Sync releases publication.** (Liveness.) The successful sync of the
/// section for `input.view` clears the publication guard for that iteration.
/// Depends 40% on trusted code (statement 40%, assumptions 0%, plumbing 0%) of 35 lines.
pub fn sync_releases_publication(input: &inputs::SyncReleasesPublication) -> bool {
    let view = input.view;
    let mut writes = JournalWrites::new();
    writes.record_append(view);
    if let Some(section) = writes.section() {
        if section != view {
            return false;
        }
        writes.record_sync();
        writes.can_publish()
    } else {
        false
    }
}

/// **Pruning leaves a durable anchor.** (Safety.) A journal section lost to
/// `input.retention` cannot be above the view of the durable finalization that
/// justified pruning. The anchor's own section survives this prune.
/// Depends 54% on trusted code (statement 54%, assumptions 0%, plumbing 0%) of 13 lines.
pub fn pruning_preserves_anchor(input: &inputs::PruningPreservesAnchor) -> bool {
    let vote = input.vote;
    let finalized = input.finalized;
    let retention = input.retention;
    let floor = crate::recovery::retention_floor(finalized, retention);
    floor <= finalized && (vote >= floor || !crate::recovery::above_finalized(vote, finalized))
}

/// **Recovery retires skipped votes.** (Safety.) If replay skips `input.vote`
/// beneath the configured floor, the signing fence still forbids fresh
/// votes in its view. The authenticated floor must be applied before replay
/// and the finalized frontier must advance monotonically.
/// Depends 75% on trusted code (statement 75%, assumptions 0%, plumbing 0%) of 12 lines.
pub fn skipped_vote_stays_retired(input: &inputs::SkippedVoteStaysRetired) -> bool {
    let vote = input.vote;
    let floor = input.floor;
    let finalized = input.finalized;
    if finalized < floor || crate::recovery::above_finalized(vote, floor) {
        return true;
    }
    !crate::recovery::above_finalized(vote, finalized)
}

/// **Recovery cannot roll back a durable anchor.** (Safety.) Startup may skip
/// reading `input.anchor` only if `input.floor` already covers it.
/// If the recovered finalization is relied on to omit persisting the
/// configured floor, it covers that floor.
/// Depends 75% on trusted code (statement 46%, assumptions 29%, plumbing 0%) of 24 lines.
pub fn durable_anchor_survives_floor(input: &inputs::DurableAnchorSurvivesFloor) -> bool {
    let anchor = input.anchor;
    let floor = input.floor;
    let recovered = replay::recovered_frontier(anchor, floor);
    let durable = if crate::recovery::anchors_floor(anchor, floor) {
        anchor
    } else {
        floor
    };
    recovered >= anchor && recovered >= floor && durable >= anchor && durable >= floor
}

/// **Replay preserves signing reservations.** (Safety.) The local vote in
/// `input.entry` restores its signing reservation and preserves reservations from
/// earlier entries in either order. Duplicate notarize and finalize votes,
/// notarize after nullify, and either order of a finalize/nullify conflict are
/// blocked even when all external signing prerequisites hold. A nullify with
/// an existing reservation can only be retried for the same view.
/// Depends 53% on trusted code (statement 30%, assumptions 7%, plumbing 16%) of 118 lines.
pub fn replay_preserves_signing_reservations(
    input: &inputs::ReplayPreservesSigningReservations,
) -> bool {
    let mut signing = copy_signing(&input.signing);
    let entry = input.entry;
    let notarized = signing.notarized || matches!(entry, replay::Entry::Notarize);
    let nullified = signing.decision.is_nullify() || matches!(entry, replay::Entry::Nullify);
    let finalized = signing.decision.is_finalize() || matches!(entry, replay::Entry::Finalize);
    // Compatible histories are a premise, since production replay panics on
    // a local nullify/finalize conflict.
    if nullified && finalized {
        return true;
    }

    replay::replay(&mut signing, entry);
    if (notarized && !signing.notarized)
        || (nullified && !signing.decision.is_nullify())
        || (finalized && !signing.decision.is_finalize())
    {
        return false;
    }
    if (notarized || nullified) && signing.reserve_notarize(true) {
        return false;
    }
    if (nullified || finalized) && signing.reserve_finalize(true, true, true) {
        return false;
    }
    if nullified {
        matches!(signing.reserve_nullify(), Some(true))
    } else if finalized {
        signing.reserve_nullify().is_none()
    } else {
        true
    }
}

/// **A crash preserves vote discipline.** (Safety.) Once `input.first` is
/// exposed, a crash cannot reopen eligibility for a competing proposal in
/// that vote class or allow a finalize/nullify conflict. A retired view is
/// fenced even if its vote record is pruned or skipped. Above the recovered
/// frontier the synced record restores the signing reservation.
/// Depends 39% on trusted code (statement 7%, assumptions 32%, plumbing 0%) of 284 lines.
pub fn crash_preserves_vote_discipline(input: &inputs::CrashPreservesVoteDiscipline) -> bool {
    let crash = &input.crash;
    let first = input.first;
    let candidate = input.candidate;
    let forbidden = incompatible(first, candidate)
        || matches!(
            (first, candidate),
            (Statement::Nullify, Statement::Notarize(_))
        );
    !forbidden || !replay::exposes_pair(crash, first, candidate)
}

/// **Certified quorum exclusion.** (Safety.) Quorum certificates for
/// `input.left` and `input.right` at the same round cannot notarize distinct proposals, finalize distinct proposals,
/// or finalize and nullify. The properties let replicas disregard duplicate
/// same-kind certificates and prevent both kinds of view resolution.
/// Depends 56% on trusted code (statement 3%, assumptions 49%, plumbing 4%) of 579 lines.
pub fn certified_quorum_exclusion(input: &inputs::CertifiedQuorumExclusion) -> bool {
    let n = input.n;
    let members: &[quorum::Member] = &input.members;
    let left = input.left;
    let right = input.right;
    !incompatible(left, right) || !quorum::certified_pair(n, members, left, right)
}

/// **Matching notarization.** (Safety.) A finalization quorum for `input.subject` includes an
/// honest signature whose original issuance used an admitted matching
/// notarization. Together with notarization uniqueness, this rules out a
/// notarization for a different proposal in the finalized round.
/// Depends 55% on trusted code (statement 3%, assumptions 48%, plumbing 4%) of 567 lines.
pub fn finalization_has_matching_notarization(
    input: &inputs::FinalizationHasMatchingNotarization,
) -> bool {
    let n = input.n;
    let members: &[quorum::Member] = &input.members;
    let subject = input.subject;
    if n == 0 || members.len() != n as usize {
        return true;
    }
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f);
    let Some((l, r, faulty)) =
        quorum::counts(members, quorum::Query::MatchingNotarization(subject, n, q))
    else {
        return true;
    };
    let q = q as u64;
    faulty > f as u64 || l < q || r < q
}

/// **Finalized rotating chains agree by prefix.** (Safety.) Given the two chains in `input`
/// through the earlier finalized tip, disagreement requires either conflicting
/// notarizations at a common view or finalization and nullification of that
/// tip. Committee receipts for the relevant signed statements cannot support
/// both. Agreement compares all payloads and parent views through the tip.
/// The right chain either includes that view or supplies its crossing edge.
/// A finalization's matching notarization comes from its honest issuance.
/// Depends 59% on trusted code (statement 4%, assumptions 51%, plumbing 4%) of 635 lines.
pub fn finalized_rotating_prefix(input: &inputs::FinalizedRotatingPrefix) -> bool {
    let n = input.n;
    let before: &[ancestry::Row] = &input.before;
    let tip = &input.tip;
    let right_edge = &input.right_edge;
    if tip.left.is_none() {
        return true;
    }
    let state = ancestry::scan(n, before);
    if !state.admitted {
        return true;
    }
    if tip.right.is_none() {
        // Genesis occupies view zero. Every slot through the tip has an
        // addressable view in the supplied epoch.
        let Some(view) = (before.len() as u64).checked_add(1) else {
            return true;
        };
        return !ancestry::admits_skipped_tip(n, view, right_edge, tip);
    }
    let final_state = ancestry::compare(n, state, tip);
    !final_state.admitted || final_state.equal_prefix
}

/// **Causal rotating histories agree by prefix.** (Safety.) Two quorum
/// finalizations derived from the issuance histories in `input` have admitted
/// paths to the common floor and agree through the earlier finalized tip.
/// The evaluator records finalizations even when an observer loses its ancestry.
/// Depends 58% on trusted code (statement 2%, assumptions 53%, plumbing 3%) of 512 lines.
pub fn causal_rotating_prefix(input: &inputs::CausalRotatingPrefix) -> bool {
    let n = input.n;
    let rows: &[history::Round] = &input.rows;
    let floor = input.floor;
    let payload = input.payload;
    match history::evaluate(n, rows, floor, payload) {
        Some(h) if h.left.sealed && h.right.sealed => h.left.linked && h.right.linked && h.equal,
        _ => true,
    }
}

/// **Stable-term finalize healing.** (Safety and liveness.) The highest earlier
/// same-term local nullify vote blocks finalize while above the observed
/// finalization frontier, and stops blocking after a covering finalization.
/// The voter supplies `input.term_start` and `input.highest_nullify` from its local evidence.
/// A covering finalization must be below the candidate view, so it remains in the
/// same term, and its authenticated quorum must be available to the signer
/// before its retry. This only opens the nullify gate on a later finalize attempt.
/// Depends 63% on trusted code (statement 39%, assumptions 0%, plumbing 24%) of 46 lines.
pub fn stable_term_finalize_heals(input: &inputs::StableTermFinalizeHeals) -> bool {
    let term_start = input.term_start;
    let view = input.view;
    let highest_nullify = input.highest_nullify;
    let before = input.before;
    let after = input.after;
    if term_start > highest_nullify
        || highest_nullify >= view
        || before >= highest_nullify
        || after < highest_nullify
        || after >= view
    {
        return true;
    }

    harness::blocking_timeout(term_start, view, before, Some(highest_nullify)).is_some()
        && harness::blocking_timeout(term_start, view, after, Some(highest_nullify)).is_none()
}

/// **Stable-term finalization excludes a covering nullification.** (Safety.)
/// Starting with an uncertified covering interval, no candidate in `input.history`
/// can certify both the nullification and a conflicting finalization. Every
/// potential healing frontier is recomputed from earlier committee receipts.
/// Depends 58% on trusted code (statement 2%, assumptions 52%, plumbing 4%) of 607 lines.
pub fn stable_cover_exclusion(input: &inputs::StableCoverExclusion) -> bool {
    let n = input.n;
    let term_start = input.term_start;
    let nullify = input.nullify;
    let end = input.end;
    let history: &[stable_term::Candidate] = &input.history;
    nullify == 0
        || nullify < term_start
        || nullify > end
        || stable_term::frontier(n, term_start, nullify, end, history) < nullify
}

/// **Handoff finality waits for the predecessor.** (Safety.) A term-start
/// proposal naming the immediate predecessor, voted for by its local
/// early-elected leader, still requires that predecessor's explicit ancestry
/// when the child's certification is restored from the journal. The model
/// receives the predecessor, role, vote and restore evidence from the voter in `input`.
/// The local term-start vote identifies the leader's own proposal under honest
/// signing. Explicit ancestry is an application-certified or finalized proposal
/// at the required view. Proposal recording requires either an exact preferred
/// parent match or an exact match to the payload currently usable at the
/// captured view. Finalize readiness itself uses the required view.
/// Depends 73% on trusted code (statement 42%, assumptions 31%, plumbing 0%) of 128 lines.
pub fn handoff_finality_requires_parent(input: &inputs::HandoffFinalityRequiresParent) -> bool {
    let previous = input.previous;
    let parent = input.parent;
    let local_early_leader = input.local_early_leader;
    let voted_notarize = input.voted_notarize;
    let n = input.n;
    let parent_receipt = &input.parent_receipt;
    let received_parent_view = input.received_parent_view;
    let explicitly_certified_or_finalized = input.explicitly_certified_or_finalized;
    let attempt_at = input.attempt_at;
    let preferred_parent_matches = input.preferred_parent_matches;
    let captured_payload = input.captured_payload;
    let valid_payload_at_recording = input.valid_payload_at_recording;
    if previous != parent || !local_early_leader || !voted_notarize {
        return true;
    }

    let captured_parent_valid = preferred_parent_matches
        || match valid_payload_at_recording {
            Some(payload) => finality::matches_parent_payload(&captured_payload, Some(&payload)),
            None => finality::matches_parent_payload(&captured_payload, None),
        };
    let exact_match = match valid_payload_at_recording {
        Some(valid_payload) => valid_payload == captured_payload,
        None => false,
    };
    if captured_parent_valid && !preferred_parent_matches && !exact_match {
        return false;
    }

    // The application endorsement belongs to this notarization. If the
    // receipt is a finalization, it is explicit ancestry without a callback.
    let explicit_ancestry = stable_term::parent_available(
        previous,
        n,
        parent_receipt,
        received_parent_view,
        explicitly_certified_or_finalized,
        attempt_at,
        captured_payload,
    );
    let required = finality::required_parent(None, Some(previous), parent, || {
        local_early_leader && voted_notarize
    });
    match required {
        Some(required) => {
            required == previous
                && finality::explicit_parent_ready(Some(required), |_| explicit_ancestry)
                    == explicit_ancestry
        }
        None => false,
    }
}

/// **Handoff finality has an explicit parent.** (Safety.) In the fixed committee of `input.members`,
/// a term-start child's notarization and finalization quorums include an honest
/// common signer. A non-proposer's term-start verification needs the captured
/// parent. An early proposer can vote without it, but its finalize path needs
/// the parent even after replay. The witness's authenticated parent shares name
/// the captured payload and precede the observed parent and signing attempt.
/// This includes a sole validator that issues both votes.
/// Depends 56% on trusted code (statement 4%, assumptions 48%, plumbing 4%) of 582 lines.
pub fn handoff_finality_has_anchored_signer(
    input: &inputs::HandoffFinalityHasAnchoredSigner,
) -> bool {
    let n = input.n;
    let members: &[quorum::Member] = &input.members;
    let parent = input.parent;
    let payload = input.payload;
    use quorum::{Query, certified_query};
    if n == 0 {
        return true;
    }
    !certified_query(
        n,
        members,
        Query::Handoff {
            parent,
            payload,
            size: n,
            quorum: quorum_size(n, max_faults_3f1(n)),
        },
    )
}

/// **Conditional collector progress.** (Liveness.) An incomplete phase driven
/// with a positive quorum of matching, valid votes produces a certificate,
/// even if invalid votes cause optimistic assembly to fall back to individual
/// attestation verification.
///
/// `input.deliveries` has one slot per signer. It records the votes
/// retained after admission and subject filtering at the start of a scheduled,
/// uncancelled attempt. `input.subject_known` means the proposal is selected for
/// notarizes and finalizes, or the round is known for nullifies. Without a
/// selected proposal, a coherent, fully preverified quorum is required.
/// The scheme returns the valid pending votes on fallback and can assemble a
/// verification-backed quorum. `input.optimistic_success` is arbitrary.
///
/// An invalid attestation racing honest ones cannot prevent an attempt from
/// producing a certificate once the collector has a quorum of valid votes.
/// Depends 61% on trusted code (statement 18%, assumptions 43%, plumbing 0%) of 135 lines.
pub fn conditional_collector_progress(input: &inputs::ConditionalCollectorProgress) -> bool {
    let quorum = input.quorum;
    let deliveries: &[collector::Delivery] = &input.deliveries;
    let subject_known = input.subject_known;
    let batchable = input.batchable;
    let optimistic_success = input.optimistic_success;
    let votes = collector::collect(deliveries);
    if quorum == 0
        || (!subject_known && votes.verified < quorum)
        || votes.valid_pending < quorum.saturating_sub(votes.verified)
    {
        return true;
    }
    collector::attempt(
        quorum,
        votes.verified,
        votes.pending,
        votes.valid_pending,
        subject_known,
        batchable,
        optimistic_success,
    )
    .is_some()
}
