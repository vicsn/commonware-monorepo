//! Causal evidence for two ordinary rotating voter histories. View numbers
//! come from their shared epoch. Network receipts identify the participant,
//! round and full signed statement, which includes the independently selected
//! parent view and payload. Times are local to this finite causal witness.
//! The same share can be delivered to both observers. A view supplies two
//! candidate headers independently. For an omitted header its observer seeks
//! a nullification. A missing receipt can break either path without stopping
//! evaluation of later candidate finalizations. Application certification is
//! granted, and only live ordinary issuance in a single rotating epoch is
//! evaluated here.
use super::super::harness;
use crate::{
    parent_span,
    signing::Signing,
    slot_core::Slot,
    threshold::{max_faults_3f1, quorum_size},
};

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Header {
    pub parent: u64,
    pub payload: u64,
}

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Build {
    pub header: Header,
    pub captured_payload: u64,
    pub local: bool,
    pub at: u64,
    pub notarized_at: u64,
    pub finalized: bool,
}

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Attempt {
    /// Origin of the authenticated share, and (for a finalizer) local admission
    /// of the matching notarization. Byzantine origins can ignore prerequisites.
    pub issued: u64,
    pub signed: Option<Header>,
    pub observed: Option<Header>,
    pub received: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Shares {
    pub left: Option<Attempt>,
    pub right: Option<Attempt>,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Voter {
    pub faulty: bool,
    pub notarize: Shares,
    pub decision: Shares,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Round {
    pub left: Option<Build>,
    pub right: Option<Build>,
    pub left_decided_at: u64,
    pub right_decided_at: u64,
    pub voters: Vec<Voter>,
}

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Output {
    pub view: u64,
    pub parent: u64,
    pub payload: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Observation {
    pub at: u64,
    pub entries: Vec<Output>,
}

#[derive(Clone, Copy)]
pub struct Head {
    pub view: u64,
    pub payload: u64,
    /// Latest certificate needed for the head and the subsequent skip span.
    pub available: u64,
    pub sealed: bool,
    /// Whether the ordered receipts have established a path from the common
    /// floor to this head and covered every later traversed view.
    pub linked: bool,
}

pub struct History {
    pub left: Head,
    pub right: Head,
    /// Equality of the two lists of signed headers through the first tip.
    pub equal: bool,
}

#[derive(Clone, Copy)]
pub enum Vote {
    Notarize,
    Finalize,
    Nullify,
}

#[derive(Clone, Copy)]
pub struct Demand {
    pub vote: Vote,
    pub subject: Option<Header>,
    pub ready: Option<u64>,
    pub collected: u64,
}

/// Reserves a second distinct attempt in the same signing phase.
fn candidate(state: &mut Signing<(), ()>, vote: Vote) -> bool {
    match vote {
        Vote::Notarize => state.reserve_notarize(true),
        Vote::Nullify => state.reserve_nullify().is_some(),
        Vote::Finalize => {
            let mut slot = Slot::new();
            slot.update_certificate(&());
            slot.finalize_candidate(state, Some(&()), true).is_some()
        }
    }
}

fn matches_receipt(d: Demand, attempt: Attempt) -> bool {
    let (Some(subject), Some(observed)) = (d.subject, attempt.observed) else {
        return false;
    };
    if observed.parent != subject.parent || observed.payload != subject.payload {
        return false;
    }
    let mut signing = Signing::<(), ()>::new();
    let mut slot = Slot::new();
    slot.update_certificate(&observed.payload);
    matches!(slot.finalize_candidate(&mut signing, Some(&observed.payload), true), Some(id) if *id == subject.payload)
}

fn signed_subject(expected: Option<Header>, received: Option<Header>) -> bool {
    match (expected, received) {
        (None, None) => true,
        (Some(a), Some(b)) => a.parent == b.parent && a.payload == b.payload,
        _ => false,
    }
}

fn enabled(d: Demand, attempt: Attempt, faulty: bool) -> bool {
    if attempt.issued >= d.collected || !signed_subject(d.subject, attempt.signed) {
        return false;
    }
    if faulty {
        return true;
    }
    match (d.vote, d.ready) {
        (Vote::Nullify, _) => true,
        (Vote::Notarize, Some(t)) => t <= attempt.issued,
        (Vote::Finalize, Some(t)) => {
            t <= attempt.received
                && attempt.received < attempt.issued
                && matches_receipt(d, attempt)
        }
        _ => false,
    }
}

fn eligible(d: Demand, attempted: Option<Attempt>, faulty: bool) -> bool {
    matches!(attempted, Some(s) if enabled(d, s, faulty))
}

/// Attributable shares for each demand. When two different statements were
/// attempted, issue them in the signer's causal order. Equal statements may
/// reuse the same signing event at both destinations.
pub fn issued(shares: &Shares, a: Demand, b: Demand, same: bool, faulty: bool) -> (bool, bool) {
    let left = eligible(a, shares.left, faulty);
    let right = eligible(b, shares.right, faulty);
    let left_first =
        matches!((shares.left, shares.right), (Some(x), Some(y)) if x.issued <= y.issued);
    reservations(a.vote, b.vote, left, right, same, faulty, left_first)
}

fn reservations(
    a: Vote,
    b: Vote,
    left: bool,
    right: bool,
    same: bool,
    faulty: bool,
    left_first: bool,
) -> (bool, bool) {
    if !left || !right || same || faulty {
        return (left, right);
    }
    let mut state = Signing::new();
    if left_first {
        (candidate(&mut state, a), candidate(&mut state, b))
    } else {
        let r = candidate(&mut state, b);
        (candidate(&mut state, a), r)
    }
}

pub struct Totals {
    pub left: u64,
    pub right: u64,
    pub faults: u64,
}

pub fn tally(voters: &[Voter], a: Demand, b: Demand, same: bool, notarize: bool) -> Totals {
    let mut t = Totals {
        left: 0,
        right: 0,
        faults: 0,
    };
    let mut i = 0;
    while i < voters.len() {
        let v = &voters[i];
        let votes = if notarize { &v.notarize } else { &v.decision };
        let (l, r) = issued(votes, a, b, same, v.faulty);
        t.left += l as u64;
        t.right += r as u64;
        t.faults += v.faulty as u64;
        i += 1;
    }
    t
}

pub fn certificates(
    n: u32,
    voters: &[Voter],
    a: Demand,
    b: Demand,
    same: bool,
    notarize: bool,
) -> (bool, bool) {
    if n == 0 || voters.len() != n as usize {
        return (false, false);
    }
    let t = tally(voters, a, b, same, notarize);
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f) as u64;
    if t.faults > f as u64 {
        return (false, false);
    }
    (t.left >= q, t.right >= q)
}

fn same_header(a: Option<Build>, b: Option<Build>) -> bool {
    matches!((a,b), (Some(x), Some(y)) if x.header.parent == y.header.parent && x.header.payload == y.header.payload)
}

fn admit(head: Head, view: u64, build: Build) -> bool {
    let parent = build.header.parent;
    if !head.linked || !parent_span::parent_precedes(parent, view) || head.available >= build.at {
        return false;
    }
    // Each processed slot since the current certified head has supplied a
    // nullification. With rotating leaders, a term covers exactly one view.
    let missing = parent_span::first_uncovered(parent, view, |cursor| {
        if cursor > head.view {
            Some(cursor.saturating_add(1))
        } else {
            None
        }
    });
    let usable = match parent_span::resolved_parent(missing, || {
        if parent == head.view {
            Some(head.payload)
        } else {
            None
        }
    }) {
        Ok(payload) => payload,
        Err(_) => None,
    };
    let bound = if build.local {
        let preferred = match parent_span::ordinary_parent((head.view, head.payload), missing) {
            Ok(parent) => Some(parent),
            Err(_) => None,
        };
        parent_span::captured_parent_valid((parent, &build.captured_payload), preferred, || usable)
    } else {
        crate::finality::matches_parent_payload(&build.captured_payload, usable.as_ref())
    };
    bound && harness::notarize_verified(&mut Signing::new(), build.local)
}

fn notarize_demand(head: Head, view: u64, node: Option<Build>) -> Demand {
    if let Some(build) = node {
        let ready = if admit(head, view, build) {
            Some(build.at)
        } else {
            None
        };
        Demand {
            vote: Vote::Notarize,
            subject: Some(build.header),
            ready,
            collected: build.notarized_at,
        }
    } else {
        Demand {
            vote: Vote::Notarize,
            subject: None,
            ready: None,
            collected: 0,
        }
    }
}

fn decision(node: Option<Build>, notarized: bool, at: u64) -> Demand {
    match node {
        Some(b) => Demand {
            vote: Vote::Finalize,
            subject: Some(b.header),
            ready: if notarized {
                Some(b.notarized_at)
            } else {
                None
            },
            collected: at,
        },
        None => Demand {
            vote: Vote::Nullify,
            subject: None,
            ready: None,
            collected: at,
        },
    }
}

fn advance(
    head: Head,
    view: u64,
    node: Option<Build>,
    notarized: bool,
    decided: bool,
    at: u64,
    ready: Option<u64>,
) -> Head {
    if head.sealed {
        return head;
    }
    match node {
        Some(b) => {
            let sealed = b.finalized && decided;
            // Record finalizations even if their notarization or ancestry is
            // missing. The claim must establish the link from the shares.
            if sealed || notarized {
                Head {
                    view,
                    payload: b.header.payload,
                    available: b.notarized_at,
                    sealed,
                    linked: ready.is_some() && notarized,
                }
            } else {
                Head {
                    linked: false,
                    ..head
                }
            }
        }
        None => Head {
            available: head.available.max(at),
            linked: head.linked && decided,
            ..head
        },
    }
}

pub fn step(n: u32, view: u64, h: History, row: &Round) -> History {
    let same = same_header(row.left, row.right);
    let a = notarize_demand(h.left, view, row.left);
    let b = notarize_demand(h.right, view, row.right);
    let (ln, rn) = certificates(n, &row.voters, a, b, same, true);
    let la = a.ready;
    let ra = b.ready;
    let a = decision(row.left, ln, row.left_decided_at);
    let b = decision(row.right, rn, row.right_decided_at);
    let same_decision = same || (row.left.is_none() && row.right.is_none());
    let (ld, rd) = certificates(n, &row.voters, a, b, same_decision, false);
    let left = advance(h.left, view, row.left, ln, ld, row.left_decided_at, la);
    let right = advance(h.right, view, row.right, rn, rd, row.right_decided_at, ra);
    let equal = h.equal && (h.left.sealed || h.right.sealed || same_decision);
    History { left, right, equal }
}

/// Observe the two payloads in the selected row if neither history has sealed
/// before it. A row can itself seal either history.
pub fn evaluate_at(
    n: u32,
    rows: &[Round],
    floor: u64,
    payload: u64,
    delivery: usize,
) -> Option<(History, Option<(u64, u64)>)> {
    let head = Head {
        view: floor,
        payload,
        available: 0,
        sealed: false,
        linked: true,
    };
    let mut h = History {
        left: head,
        right: head,
        equal: true,
    };
    let mut view = floor;
    let mut i = 0;
    let mut selected = None;
    while i < rows.len() {
        view = view.checked_add(1)?;
        let row = &rows[i];
        selected = select(row, &h, i == delivery, selected);
        h = step(n, view, h, row);
        i += 1;
    }
    Some((h, selected))
}

fn select(
    row: &Round,
    state: &History,
    at_delivery: bool,
    selected: Option<(u64, u64)>,
) -> Option<(u64, u64)> {
    if at_delivery && !state.left.sealed && !state.right.sealed {
        if let (Some(left), Some(right)) = (row.left, row.right) {
            return Some((left.header.payload, right.header.payload));
        }
    }
    selected
}

pub fn evaluate(n: u32, rows: &[Round], floor: u64, payload: u64) -> Option<History> {
    let (history, _) = evaluate_at(n, rows, floor, payload, usize::MAX)?;
    Some(history)
}

/// Checks both observations against the same issuance evidence.
pub fn outputs_admitted(
    n: u32,
    rows: &[Round],
    floor: u64,
    payload: u64,
    left: &Observation,
    right: &Observation,
) -> bool {
    let Some(h) = evaluate(n, rows, floor, payload) else {
        return false;
    };
    observes(rows, floor, h.left, true, left) && observes(rows, floor, h.right, false, right)
}

/// Checks the independently supplied output against the observer's retained
/// lineage. A nonempty log requires the sealing receipt by `observation.at`.
/// A published prefix can lag behind the full sealed lineage.
pub fn observes(
    rows: &[Round],
    floor: u64,
    head: Head,
    left: bool,
    observation: &Observation,
) -> bool {
    let entries: &[Output] = &observation.entries;
    if entries.is_empty() {
        return true;
    }
    head.sealed && binds(rows, floor, head.view, left, entries, observation.at)
}

fn binds(rows: &[Round], mut view: u64, tip: u64, left: bool, log: &[Output], at: u64) -> bool {
    let mut i = 0;
    let mut j = 0;
    let mut valid = true;
    while valid && i < rows.len() && view < tip {
        view += 1;
        let row = &rows[i];
        let (node, decided_at) = if left {
            (row.left, row.left_decided_at)
        } else {
            (row.right, row.right_decided_at)
        };
        if let Some(node) = node {
            if j < log.len() {
                let output = &log[j];
                valid = output.view == view
                    && output.parent == node.header.parent
                    && output.payload == node.header.payload;
                j += 1;
            }
        }
        if view == tip && decided_at > at {
            valid = false;
        }
        i += 1;
    }
    valid && view == tip && j == log.len()
}
