//! A single fixed term, committee and candidate nullification at view u.
//! Each candidate supplies both signer sets for the nullification and a
//! finalization in that term. A successful finalization is available for
//! healing only after its supporting votes. Visiting the candidates in causal
//! order permits any later signer to see every admitted earlier frontier.
//! Other local gates and delayed deliveries can only withhold votes.
//! Local timeouts apply to the current view; successful certification at a
//! later view advances the voter past the earlier timeout view.

use super::quorum::{Member, StableTerm, certified_stable};

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Candidate {
    pub view: u64,
    pub members: Vec<Member>,
}

fn advance(
    n: u32,
    term_start: u64,
    nullify: u64,
    end: u64,
    frontier: u64,
    candidate: &Candidate,
) -> u64 {
    if candidate.view < nullify || candidate.view > end || candidate.view <= frontier {
        return frontier;
    }
    if certified_stable(
        n,
        &candidate.members,
        &StableTerm {
            term_start,
            nullify,
            finalize: candidate.view,
            frontier,
        },
    ) {
        candidate.view
    } else {
        frontier
    }
}

pub fn frontier(n: u32, term_start: u64, nullify: u64, end: u64, candidates: &[Candidate]) -> u64 {
    // Grant all signers the strongest initially available earlier finalization.
    let mut frontier = nullify.saturating_sub(1);
    let mut i = 0;
    while i < candidates.len() {
        frontier = advance(n, term_start, nullify, end, frontier, &candidates[i]);
        i += 1;
    }
    frontier
}

pub fn parent_available(
    previous: u64,
    n: u32,
    parent_receipt: &Member,
    received_parent_view: u64,
    explicitly_certified_or_finalized: bool,
    attempt_at: u64,
    captured_payload: u64,
) -> bool {
    use super::quorum::admitted_before;
    use crate::threshold::{max_faults_3f1, quorum_size};
    explicitly_certified_or_finalized
        && n != 0
        && received_parent_view == previous
        && parent_receipt.finalize_at == attempt_at
        && admitted_before(
            parent_receipt,
            captured_payload,
            n,
            quorum_size(n, max_faults_3f1(n)),
        )
}
