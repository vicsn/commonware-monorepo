//! Stable-term evidence and pipelined handoff finality.

mod model;

use crate::finality;
use super::quorum_model::Member;

/// **Stable-term finalize healing.** (Safety and liveness.) The highest earlier
/// same-term local nullify vote blocks finalize while above the observed
/// finalization frontier, and stops blocking after a covering finalization.
/// The voter supplies the term start and highest vote from its local evidence.
/// A covering finalization must be below the candidate view, so it remains in the
/// same term, and its authenticated quorum must be available to the signer
/// before its retry. This only opens the nullify gate on a later finalize attempt.
pub fn stable_term_finalize_heals(
    term_start: u64,
    view: u64,
    highest_nullify: u64,
    before: u64,
    after: u64,
) -> bool {
    if term_start > highest_nullify
        || highest_nullify >= view
        || before >= highest_nullify
        || after < highest_nullify
        || after >= view
    {
        return true;
    }

    finality::unhealed_nullify(Some(highest_nullify), before).is_some()
        && finality::unhealed_nullify(Some(highest_nullify), after).is_none()
}

/// **Stable-term finalization excludes a covering nullification.** (Safety.)
/// Starting with an uncertified covering interval, no candidate in that term
/// can certify both the nullification and a conflicting finalization. Every
/// potential healing frontier is recomputed from earlier committee receipts.
pub fn stable_cover_exclusion(n: u32, term_start: u64, nullify: u64, end: u64, history: &[model::Candidate]) -> bool {
    nullify == 0 || nullify < term_start || nullify > end ||
        model::frontier(n, nullify, end, history) < nullify
}

/// **Handoff finality waits for the predecessor.** (Safety.) A term-start
/// proposal naming the immediate predecessor, voted for by its local
/// early-elected leader, still requires that predecessor's explicit ancestry
/// when the child's certification is restored from the journal. The model
/// receives the predecessor, role, vote and restore evidence from the voter.
/// The local term-start vote identifies the leader's own proposal under honest
/// signing. Explicit ancestry is an application-certified or finalized proposal
/// at the required view. Proposal recording requires either an exact preferred
/// parent match or an exact match to the payload currently usable at the
/// captured view. Finalize readiness itself uses the required view.
pub fn handoff_finality_requires_parent(
    previous: u64,
    parent: u64,
    local_early_leader: bool,
    voted_notarize: bool,
    n: u32,
    parent_receipt: &Member,
    received_parent_view: u64,
    explicitly_certified_or_finalized: bool,
    attempt_at: u64,
    preferred_parent_matches: bool,
    captured_payload: u64,
    valid_payload_at_recording: Option<u64>,
) -> bool {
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
    let explicit_ancestry = model::parent_available(
        previous, n, parent_receipt, received_parent_view, explicitly_certified_or_finalized,
        attempt_at, captured_payload,
    );
    let required = finality::handoff_parent(previous, parent, local_early_leader, voted_notarize);
    match required {
        Some(required) => {
            required == previous
                && finality::explicit_parent_ready(true, explicit_ancestry) == explicit_ancestry
        }
        None => false,
    }
}

/// **Handoff finality has an explicit parent.** (Safety.) In a fixed committee
/// a term-start child's notarization and finalization quorums include an honest
/// common signer. A non-proposer's term-start verification needs the captured
/// parent. An early proposer can vote without it, but its finalize path needs
/// the parent even after replay. The witness's authenticated parent shares name
/// the captured payload and precede the observed parent and signing attempt.
/// This includes a sole validator that issues both votes.
pub fn handoff_finality_has_anchored_signer(n: u32, members: &[Member], parent: u64, payload: u64) -> bool {
    use super::quorum_model::{certified_query, Query};
    use crate::threshold::{quorum_size, max_faults_3f1};
    if n == 0 { return true; }
    !certified_query(n, members, Query::Handoff {
        parent, payload, size: n, quorum: quorum_size(n, max_faults_3f1(n))
    })
}
