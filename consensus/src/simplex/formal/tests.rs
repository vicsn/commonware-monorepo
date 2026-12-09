//! Run the claims on production signing, ancestry, and assembly decisions.

use super::{
    claims::{self, inputs},
    environment::model::{
        collector::{Delivery, attempt, collect},
        history::{Attempt, Build, Header, Round, Shares, Voter, evaluate},
    },
};

#[test]
fn invalid_pending_vote_triggers_fallback_with_valid_quorum() {
    let rows = vec![
        Delivery::Verified,
        Delivery::PendingValid,
        Delivery::PendingInvalid,
        Delivery::PendingValid,
    ];
    let votes = collect(&rows);
    assert!(claims::conditional_collector_progress(
        &inputs::ConditionalCollectorProgress {
            quorum: 3,
            deliveries: rows,
            subject_known: true,
            batchable: true,
            optimistic_success: false,
        }
    ));
    assert_eq!(
        (votes.verified, votes.pending, votes.valid_pending),
        (1, 3, 2)
    );
    assert!(
        attempt(
            3,
            votes.verified,
            votes.pending,
            votes.valid_pending,
            true,
            true,
            false
        )
        .is_some()
    );
    assert!(
        attempt(
            4,
            votes.verified,
            votes.pending,
            votes.valid_pending,
            true,
            true,
            false
        )
        .is_none()
    );
}

fn proposal(parent: u64, old: u64, payload: u64, time: u64, local: bool, finalized: bool) -> Build {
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
    assert!(claims::causal_rotating_prefix(
        &inputs::CausalRotatingPrefix {
            n: 4,
            rows,
            floor: 0,
            payload: 99,
        }
    ));

    let mut rows = make();
    retarget_right(
        &mut rows[3],
        Header {
            parent: 1,
            payload: 9,
        },
    );
    assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
    let mut rows = make();
    rows[1].right.as_mut().unwrap().captured_payload = 6;
    assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
    let mut rows = make();
    rows[0].voters[0].decision.right = None;
    rows[0].voters[1].decision.right = None;
    assert!(!evaluate(4, &rows, 0, 99).unwrap().right.sealed);
    let mut rows = make();
    retarget_right(
        &mut rows[1],
        Header {
            parent: 0,
            payload: 42,
        },
    );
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

#[cfg(feature = "arbitrary")]
#[test]
fn arbitrary_inputs_drive_claims() {
    use super::fuzz::{Claim, check};
    use arbitrary::{Arbitrary, Unstructured};
    use std::{collections::HashSet, mem::discriminant};

    let mut decoded = HashSet::new();
    for seed in 0..=255u8 {
        let mut bytes = [0; 512];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = seed.wrapping_add(i as u8).rotate_left((i % 8) as u32);
        }
        if let Ok(claim) = Claim::arbitrary(&mut Unstructured::new(&bytes)) {
            decoded.insert(discriminant(&claim));
            assert!(check(claim), "claim failed for seed {seed}");
        }
    }
    assert_eq!(decoded.len(), 21);
}

#[test]
fn replayed_vote_and_notarization_bind_distinct_subjects() {
    for notarized in [1, 2] {
        assert!(claims::vote_subjects_follow_round_evidence(
            &inputs::VoteSubjectsFollowRoundEvidence {
                voted: 1,
                notarized
            }
        ));
    }
}

#[test]
fn finalization_receipt_follows_observed_subject_across_replay() {
    use super::environment::model::quorum::{Member, NotarizeReceipt, Query, counts};

    for replayed_notarize in [None, Some(1), Some(2)] {
        let members = [Member {
            faulty: false,
            left: true,
            right: true,
            right_first: false,
            crash: None,
            observed: Some(2),
            replayed_notarize,
            certified: true,
            finalize_at: 6,
            notarization_at: 5,
            local_early_leader: false,
            received_parent_view: 0,
            notarize_receipts: vec![Some(NotarizeReceipt {
                subject: 2,
                issued_at: 4,
            })],
        }];
        assert_eq!(
            counts(&members, Query::MatchingNotarization(1, 1, 1)),
            Some((0, 1, 0))
        );
        assert_eq!(counts(&members, Query::MatchingNotarization(2, 1, 1)), None);
    }
}

#[test]
fn durable_vote_can_recover_only_compatible_issuance() {
    use super::{
        claims::terms::Statement,
        environment::model::replay::{Crash, exposes_pair},
    };

    let crash = Crash {
        view: 5,
        anchor: 2,
        retention: 1,
        floor: 2,
        synced: true,
    };
    let first = Statement::Notarize(1);
    assert!(!exposes_pair(&crash, first, Statement::Notarize(2)));
    assert!(exposes_pair(&crash, first, Statement::Finalize(2)));
    assert!(!exposes_pair(
        &Crash {
            synced: false,
            ..crash
        },
        first,
        Statement::Finalize(2)
    ));
}

#[test]
fn issued_or_replayed_votes_keep_their_ancestry_requirements() {
    use super::environment::model::{
        quorum::{Member, NotarizeReceipt, Query, counts},
        replay::Crash,
    };

    let handoff = Query::Handoff {
        parent: 4,
        payload: 42,
        size: 1,
        quorum: 1,
    };
    for crashed in [false, true] {
        let mut members = [Member {
            faulty: false,
            left: true,
            right: true,
            right_first: false,
            crash: crashed.then_some(Crash {
                view: 5,
                anchor: 0,
                retention: 1,
                floor: 0,
                synced: true,
            }),
            observed: None,
            replayed_notarize: None,
            certified: true,
            finalize_at: 6,
            notarization_at: 5,
            local_early_leader: true,
            received_parent_view: 3,
            notarize_receipts: vec![Some(NotarizeReceipt {
                subject: 42,
                issued_at: 4,
            })],
        }];
        assert_eq!(counts(&members, handoff), Some((1, 0, 0)));
        members[0].local_early_leader = false;
        assert_eq!(counts(&members, handoff), Some((0, 1, 0)));
        members[0].received_parent_view = 4;
        assert_eq!(counts(&members, handoff), None);
        members[0].local_early_leader = true;
        assert_eq!(counts(&members, handoff), None);
        members[0].notarize_receipts[0].as_mut().unwrap().subject = 43;
        assert_eq!(counts(&members, handoff), Some((1, 0, 0)));

        if let Some(crash) = &mut members[0].crash {
            crash.view = 2;
        }
        let stable_term = |frontier| Query::StableTerm {
            term_start: 1,
            nullify: 2,
            finalize: 3,
            frontier,
        };
        assert_eq!(counts(&members, stable_term(1)), Some((1, 0, 0)));
        assert_eq!(counts(&members, stable_term(2)), Some((1, 1, 0)));
    }
}
