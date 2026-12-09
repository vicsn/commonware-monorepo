//! Two independently supplied certificate candidates in one epoch, view and committee.
//! Each slice index represents one distinct participant. Authenticated shares are
//! attributable to this participant and to the full statement. Signers can withhold
//! either share. A Byzantine participant can supply both without a valid history.
//!
//! Honest support is projected onto the two candidate issuance attempts in local
//! order. The live case grants every application and scheduling prerequisite and
//! omits intervening reservations, which can only close a round-local vote lock.
//! A crash between the attempts uses the sync, retention and replay decisions.
//! A finalize receipt additionally needs the subject bound by its notarization.
//! A proposal ID identifies the complete proposal within this epoch and view.

use super::replay::{Crash, exposes_pair, finalize_from_certificate, issues};
use crate::{formal::claims::terms::Statement, signing::Signing};

/// An authenticated notarize share of this committee member in the current round.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct NotarizeReceipt {
    pub subject: u64,
    pub issued_at: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Member {
    pub faulty: bool,
    pub left: bool,
    pub right: bool,
    pub right_first: bool,
    pub crash: Option<Crash>,
    pub observed: Option<u64>,
    /// A surviving local notarize subject when projecting certificate-first restart.
    pub replayed_notarize: Option<u64>,
    pub certified: bool,
    pub finalize_at: u64,
    pub notarization_at: u64,
    pub local_early_leader: bool,
    pub received_parent_view: u64,
    /// One slot per member in the same committee as the finalize vote.
    pub notarize_receipts: Vec<Option<NotarizeReceipt>>,
}

/// Exclusion drives both candidates. Matching searches the finalizer quorum for
/// a member whose prior authenticated notarization bound its finalize subject.
#[derive(Clone, Copy)]
pub enum Query {
    Exclusion(Statement, Statement),
    MatchingNotarization(u64, u32, u32),
    StableTerm {
        nullify: u64,
        finalize: u64,
        frontier: u64,
    },
    Handoff {
        parent: u64,
        payload: u64,
        size: u32,
        quorum: u32,
    },
}

fn second_issued(member: &Member, first: Statement, second: Statement) -> bool {
    if let Some(crash) = &member.crash {
        return exposes_pair(crash, first, second);
    }
    let mut state = Signing::new();
    issues(&mut state, first) && issues(&mut state, second)
}

/// Checks the separately supplied notarization before using it to issue a
/// finalize share. The transcript orders issuance, admission and local signing.
pub fn admitted_before(member: &Member, subject: u64, size: u32, quorum: u32) -> bool {
    if member.notarize_receipts.len() != size as usize
        || member.notarization_at >= member.finalize_at
    {
        return false;
    }
    let mut count = 0u32;
    let mut i = 0;
    while i < member.notarize_receipts.len() {
        if let Some(receipt) = &member.notarize_receipts[i] {
            if receipt.subject == subject && receipt.issued_at < member.notarization_at {
                count = count.saturating_add(1);
            }
        }
        i += 1;
    }
    count >= quorum
}

fn supports(member: &Member, query: Query) -> (bool, bool) {
    match query {
        Query::Exclusion(left, right) => {
            if member.faulty {
                return (member.left, member.right);
            }
            let signs_left = member.left && issues(&mut Signing::new(), left);
            let signs_right = member.right && issues(&mut Signing::new(), right);
            if !signs_left || !signs_right {
                return (signs_left, signs_right);
            }
            if member.right_first {
                (second_issued(member, right, left), true)
            } else {
                (true, second_issued(member, left, right))
            }
        }
        Query::Handoff {
            parent,
            payload,
            size,
            quorum,
        } => {
            if member.faulty || !member.left || !member.right {
                return (member.left, member.right);
            }
            // An honest signer in both quorums either verified the term-start
            // proposal on explicit ancestry, or voted early as the proposer.
            // In the latter case its finalize reservation waits for that parent.
            let explicit = member.certified
                && member.received_parent_view == parent
                && admitted_before(member, payload, size, quorum);
            let required =
                crate::finality::handoff_parent(parent, parent, member.local_early_leader, true);
            if required.is_some() {
                (true, crate::finality::explicit_parent_ready(true, explicit))
            } else {
                (explicit, true)
            }
        }
        Query::StableTerm {
            nullify,
            finalize,
            frontier,
        } => {
            if member.faulty || !member.left || !member.right {
                return (member.left, member.right);
            }
            if nullify == finalize {
                let mut signing = Signing::<(), ()>::new();
                signing.reserve_nullify();
                return (true, signing.reserve_finalize(true, true, true));
            }
            // Finalize at a later view follows certification and view advance.
            // A current-view timeout at the lower view must precede that attempt.
            // Only the weakest blocker is needed: any higher local nullify vote
            // also withholds this finalize vote until covered.
            let blocked = crate::finality::unhealed_nullify(Some(nullify), frontier).is_some();
            (true, !blocked)
        }
        Query::MatchingNotarization(subject, size, quorum) => {
            if !member.left || member.faulty {
                return (member.left, true);
            }
            let Some(observed) = member.observed else {
                return (false, true);
            };
            if !admitted_before(member, observed, size, quorum) {
                return (false, true);
            }
            let mut signing = Signing::new();
            let candidate = finalize_from_certificate(
                &mut signing,
                observed,
                member.certified,
                member.replayed_notarize,
            );
            (matches!(candidate, Some(id) if id == subject), true)
        }
    }
}

fn has_witness(member: &Member, query: Query) -> bool {
    match query {
        Query::MatchingNotarization(subject, size, quorum) => {
            matches!(member.observed, Some(id) if id == subject)
                && admitted_before(member, subject, size, quorum)
        }
        Query::Handoff {
            parent,
            payload,
            size,
            quorum,
        } => {
            member.received_parent_view == parent
                && member.certified
                && admitted_before(member, payload, size, quorum)
        }
        _ => false,
    }
}

/// Returns both support counts and the fault count. For a matching query an
/// honest signer whose admitted finalize vote binds the observed notarization
/// establishes the existential witness immediately.
pub fn counts(members: &[Member], query: Query) -> Option<(u64, u64, u64)> {
    let mut l = 0;
    let mut r = 0;
    let mut f = 0;
    let mut i = 0;
    while i < members.len() {
        let member = &members[i];
        let (a, b) = supports(member, query);
        if has_witness(member, query) & a & b & !member.faulty {
            return None;
        }
        l += a as u64;
        r += b as u64;
        f += member.faulty as u64;
        i += 1;
    }
    Some((l, r, f))
}

/// Whether both independently supplied candidate certificates have a quorum of
/// attributable shares under the committee fault bound.
pub fn certified_pair(n: u32, members: &[Member], left: Statement, right: Statement) -> bool {
    certified_query(n, members, Query::Exclusion(left, right))
}

pub fn certified_query(n: u32, members: &[Member], query: Query) -> bool {
    use crate::threshold::{max_faults_3f1, quorum_size};
    if n == 0 || members.len() != n as usize {
        return false;
    }
    let Some((l, r, faulty)) = counts(members, query) else {
        return false;
    };
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f) as u64;
    faulty <= f as u64 && l >= q && r >= q
}
