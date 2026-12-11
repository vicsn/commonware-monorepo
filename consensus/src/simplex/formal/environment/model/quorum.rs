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
use crate::threshold::{max_faults_3f1, quorum_size};
use crate::{
    formal::{claims::terms::Statement, environment::harness},
    signing::Signing,
    slot_core::Slot,
};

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

pub(in crate::formal) trait Pair {
    fn supports(&self, member: &Member) -> (bool, bool);
    fn witness(&self, member: &Member) -> bool;
}

struct Exclusion(Statement, Statement);

impl Pair for Exclusion {
    fn supports(&self, member: &Member) -> (bool, bool) {
        let Exclusion(left, right) = *self;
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

    fn witness(&self, _: &Member) -> bool {
        false
    }
}

pub struct Handoff {
    pub parent: u64,
    pub payload: u64,
    pub size: u32,
    pub quorum: u32,
}

impl Handoff {
    fn anchored(&self, member: &Member) -> bool {
        member.received_parent_view == self.parent
            && member.certified
            && admitted_before(member, self.payload, self.size, self.quorum)
    }
}

impl Pair for Handoff {
    fn supports(&self, member: &Member) -> (bool, bool) {
        let parent = self.parent;
        let payload = self.payload;
        if member.faulty || !member.left || !member.right {
            return (member.left, member.right);
        }
        // An honest signer in both quorums either verified the term-start
        // proposal on explicit ancestry, or voted early as the proposer.
        // In the latter case its finalize reservation waits for that parent.
        let explicit = self.anchored(member);
        let mut signing = Signing::<(), ()>::new();
        // A published local vote above the restart floor is supplied
        // by replay. A retired child cannot issue the later finalize.
        if member.crash.is_some() {
            let _ = Slot::new().replay_notarize(&mut signing, ());
        } else {
            harness::notarize_verified(&mut signing, member.local_early_leader);
        }
        let required = crate::finality::required_parent(None, Some(parent), parent, || {
            member.local_early_leader && signing.notarized
        });
        if member.local_early_leader {
            (
                signing.notarized,
                crate::finality::explicit_parent_ready(required, |view| {
                    view == member.received_parent_view && explicit
                }),
            )
        } else {
            // Peer verification used the certified payload at the named
            // view. The witness keeps the exact captured payload.
            let usable = if explicit { Some(payload) } else { None };
            (
                crate::finality::matches_parent_payload(&payload, usable.as_ref()),
                true,
            )
        }
    }

    fn witness(&self, member: &Member) -> bool {
        self.anchored(member)
    }
}

pub struct StableTerm {
    pub term_start: u64,
    pub nullify: u64,
    pub finalize: u64,
    pub frontier: u64,
}

impl Pair for StableTerm {
    fn supports(&self, member: &Member) -> (bool, bool) {
        let Self {
            term_start,
            nullify,
            finalize,
            frontier,
        } = *self;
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
        let mut timeout = Signing::<(), ()>::new();
        // A replay with an unhealed vote has neither pruned it nor
        // advanced past it with the configured finalized floor.
        if member.crash.is_some() {
            timeout.replay_nullify();
        } else {
            timeout.reserve_nullify();
        }
        let recorded = if timeout.decision.is_nullify() {
            Some(nullify)
        } else {
            None
        };
        let blocked = harness::blocking_timeout(term_start, finalize, frontier, recorded).is_some();
        (true, !blocked)
    }

    fn witness(&self, _: &Member) -> bool {
        false
    }
}

pub(in crate::formal) fn counts<P: Pair>(members: &[Member], pair: &P) -> Option<(u64, u64, u64)> {
    let mut l = 0;
    let mut r = 0;
    let mut f = 0;
    let mut i = 0;
    while i < members.len() {
        let member = &members[i];
        let (a, b) = pair.supports(member);
        if pair.witness(member) & a & b & !member.faulty {
            return None;
        }
        l += a as u64;
        r += b as u64;
        f += member.faulty as u64;
        i += 1;
    }
    Some((l, r, f))
}

pub fn certified_pair(n: u32, members: &[Member], left: Statement, right: Statement) -> bool {
    certified(n, members, &Exclusion(left, right))
}

pub fn certified_stable(n: u32, members: &[Member], pair: &StableTerm) -> bool {
    certified(n, members, pair)
}

pub fn certified_unanchored(n: u32, members: &[Member], pair: &Handoff) -> bool {
    certified(n, members, pair)
}

fn certified<P: Pair>(n: u32, members: &[Member], pair: &P) -> bool {
    if n == 0 || members.len() != n as usize {
        return false;
    }
    let Some((l, r, faulty)) = counts(members, pair) else {
        return false;
    };
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f) as u64;
    faulty <= f as u64 && l >= q && r >= q
}

fn matching_finalize(member: &Member, subject: u64, size: u32, quorum: u32) -> bool {
    if !member.left || member.faulty {
        return member.left;
    }
    let Some(observed) = member.observed else {
        return false;
    };
    if !admitted_before(member, observed, size, quorum) {
        return false;
    }
    let mut signing = Signing::new();
    let candidate = finalize_from_certificate(
        &mut signing,
        observed,
        member.certified,
        member.replayed_notarize,
    );
    matches!(candidate, Some(id) if id == subject)
}

fn matching_observation(member: &Member, subject: u64, n: u32, q: u32) -> bool {
    matches!(member.observed, Some(id) if id == subject) && admitted_before(member, subject, n, q)
}

/// Returns whether the members produce a finalize quorum lacking an honest
/// issuer who observed a timely, matching notarization.
pub fn unmatched_finalization(n: u32, members: &[Member], subject: u64) -> bool {
    if n == 0 || members.len() != n as usize {
        return false;
    }
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f);
    let mut shares = 0u32;
    let mut faults = 0u32;
    let mut i = 0;
    while i < members.len() {
        let member = &members[i];
        let issued = matching_finalize(member, subject, n, q);
        let witness = matching_observation(member, subject, n, q);
        if issued & !member.faulty & witness {
            return false;
        }
        shares = shares.saturating_add(issued as u32);
        faults = faults.saturating_add(member.faulty as u32);
        i += 1;
    }
    faults <= f && shares >= q
}

/// Honest issuers of the finalization and the prior notarization it used.
pub struct MatchingWitness {
    pub finalizer: usize,
    pub notarizer: usize,
    pub subject: u64,
    pub notarize_at: u64,
    pub admitted_at: u64,
    pub finalize_at: u64,
}

/// Admits the supplied signer set and identifies both honest issuers. The
/// notarizer comes from the finalizer's own authenticated prior receipts.
pub fn matching_witness(
    n: u32,
    members: &[Member],
    finalizers: &[bool],
    subject: u64,
) -> Option<MatchingWitness> {
    if n == 0 || members.len() != n as usize || finalizers.len() != n as usize {
        return None;
    }
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f);
    let finalizer = honest_finalizer(members, finalizers, subject, n, f, q)?;
    let member = &members[finalizer];
    if !matching_observation(member, subject, n, q) {
        return None;
    }
    let (notarizer, notarize_at) = honest_notarizer(members, member, subject)?;
    Some(MatchingWitness {
        finalizer,
        notarizer,
        subject,
        notarize_at,
        admitted_at: member.notarization_at,
        finalize_at: member.finalize_at,
    })
}

fn honest_finalizer(
    members: &[Member],
    finalizers: &[bool],
    subject: u64,
    n: u32,
    f: u32,
    q: u32,
) -> Option<usize> {
    let mut shares = 0u32;
    let mut faults = 0u32;
    let mut i = 0;
    let mut finalizer = None;
    while i < members.len() {
        let member = &members[i];
        let share = finalizers[i];
        let issued = matching_finalize(member, subject, n, q);
        if share & !issued {
            return None;
        }
        shares = shares.saturating_add(share as u32);
        if share & !member.faulty {
            finalizer = Some(i);
        }
        faults = faults.saturating_add(member.faulty as u32);
        i += 1;
    }
    if faults > f || shares < q {
        return None;
    }
    finalizer
}

fn honest_notarizer(members: &[Member], member: &Member, subject: u64) -> Option<(usize, u64)> {
    let mut notarizer = 0;
    while notarizer < members.len() {
        if !members[notarizer].faulty {
            if let Some(receipt) = &member.notarize_receipts[notarizer] {
                if receipt.subject == subject && receipt.issued_at < member.notarization_at {
                    return Some((notarizer, receipt.issued_at));
                }
            }
        }
        notarizer += 1;
    }
    None
}
