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
use crate::{
    parent_span,
    signing::Signing,
    slot_core::Slot,
    threshold::{max_faults_3f1, quorum_size},
};

#[derive(Clone, Copy)]
pub struct Header {
    pub parent: u64,
    pub payload: u64,
}

#[derive(Clone, Copy)]
pub struct Build {
    pub header: Header,
    pub captured_payload: u64,
    pub local: bool,
    pub at: u64,
    pub notarized_at: u64,
    pub finalized: bool,
}

#[derive(Clone, Copy)]
pub struct Attempt {
    /// Origin of the authenticated share, and (for a finalizer) local admission
    /// of the matching notarization. Byzantine origins can ignore prerequisites.
    pub issued: u64,
    pub signed: Option<Header>,
    pub observed: Option<Header>,
    pub received: u64,
}

pub struct Shares {
    pub left: Option<Attempt>,
    pub right: Option<Attempt>,
}

pub struct Voter {
    pub faulty: bool,
    pub notarize: Shares,
    pub decision: Shares,
}

pub struct Round {
    pub left: Option<Build>,
    pub right: Option<Build>,
    pub left_decided_at: u64,
    pub right_decided_at: u64,
    pub voters: Vec<Voter>,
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
    if build.local {
        matches!(parent_span::ordinary_parent((head.view, head.payload), missing),
            Ok((v, p)) if v == parent && p == build.captured_payload)
    } else {
        matches!(parent_span::resolved_parent(missing, || {
            if parent == head.view { Some(head.payload) } else { None }
        }), Ok(Some(p)) if p == build.captured_payload)
    }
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

pub fn evaluate(n: u32, rows: &[Round], floor: u64, payload: u64) -> Option<History> {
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
    while i < rows.len() {
        view = view.checked_add(1)?;
        h = step(n, view, h, &rows[i]);
        i += 1;
    }
    Some(h)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proposal(
        parent: u64,
        old: u64,
        payload: u64,
        time: u64,
        local: bool,
        finalized: bool,
    ) -> Build {
        Build {
            header: Header { parent, payload },
            captured_payload: old,
            at: time,
            notarized_at: time + 2,
            local,
            finalized,
        }
    }

    fn round(left: Option<Build>, right: Option<Build>, time: u64) -> Round {
        let voters = (0..4)
            .map(|_| {
                let n = |node: Option<Build>| {
                    Some(Attempt {
                        issued: time + 1,
                        signed: node.map(|b| b.header),
                        observed: None,
                        received: 0,
                    })
                };
                let d = |node: Option<Build>| {
                    Some(Attempt {
                        issued: time + 4,
                        signed: node.map(|b| b.header),
                        observed: node.map(|b| b.header),
                        received: time + 3,
                    })
                };
                Voter {
                    faulty: false,
                    notarize: Shares {
                        left: n(left),
                        right: n(right),
                    },
                    decision: Shares {
                        left: d(left),
                        right: d(right),
                    },
                }
            })
            .collect();
        Round {
            left,
            right,
            left_decided_at: time + 5,
            right_decided_at: time + 5,
            voters,
        }
    }

    fn retarget_right(row: &mut Round, header: Header) {
        row.right.as_mut().unwrap().header = header;
        for member in &mut row.voters {
            member.notarize.right.as_mut().unwrap().signed = Some(header);
            let attempt = member.decision.right.as_mut().unwrap();
            attempt.signed = Some(header);
            attempt.observed = Some(header);
        }
    }

    #[test]
    fn unequal_final_tips_from_admitted_ordinary_paths() {
        let make = || {
            let mut rows = vec![
                round(None, None, 10),
                round(
                    Some(proposal(0, 99, 7, 20, true, true)),
                    Some(proposal(0, 99, 7, 20, false, false)),
                    20,
                ),
                round(None, None, 30),
                round(None, Some(proposal(2, 7, 9, 40, true, true)), 40),
            ];
            for v in &mut rows[3].voters {
                v.decision.left = None;
            }
            rows
        };
        let rows = make();
        let result = evaluate(4, &rows, 0, 99).unwrap();
        assert!(result.left.sealed && result.right.sealed && result.equal);
        assert_eq!((result.left.view, result.right.view), (2, 4));

        let mut rows = make();
        retarget_right(&mut rows[3], Header { parent: 1, payload: 9 });
        assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
        let mut rows = make();
        rows[1].right.as_mut().unwrap().captured_payload = 6;
        assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
        let mut rows = make();
        rows[0].voters[0].decision.right = None;
        rows[0].voters[1].decision.right = None;
        assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
        let mut rows = make();
        retarget_right(&mut rows[1], Header { parent: 0, payload: 42 });
        let result = evaluate(4, &rows, 0, 99).unwrap();
        assert!(result.left.sealed && !result.right.sealed);
        let mut rows = make();
        for member in &mut rows[1].voters {
            member.decision.left.as_mut().unwrap().observed = Some(Header {
                parent: 1,
                payload: 7,
            });
        }
        assert!(!evaluate(4, &rows, 0, 99).unwrap().left.sealed);
        let mut rows = make();
        for member in &mut rows[1].voters {
            member.decision.left.as_mut().unwrap().received = 21;
        }
        assert!(!evaluate(4, &rows, 0, 99).unwrap().left.sealed);
    }
}
