//! Runs of the symbolic handshake, and a differential test against production's public steps.

use super::{
    super::{
        Context as Ctx, Error, Version, dial_end, dial_start, listen_end, listen_start,
        rules::{self, Context, Rejection, Syn, SynAck, Terms, Window},
    },
    claims,
    model::{
        attacker::{Recipe, derive},
        hashed::{Hash, Hashed, Keyed},
        instance::{Draw, Native, Signer},
        terms::{self, Term},
        trace::{Action, Event, Trace, execute},
    },
};
use crate::{Signer as _, ed25519};
use commonware_utils::test_rng;

fn dial(dialer: u64, listener: u64) -> Action {
    Action::Dial {
        dialer,
        listener,
        namespace: 7,
        early: true,
        now: 10,
        start: 0,
        end: 100,
    }
}

fn listen(listener: u64, dialer: u64, syn: usize) -> Action {
    Action::Listen {
        listener,
        dialer,
        namespace: 7,
        early: true,
        now: 20,
        start: 0,
        end: 100,
        syn,
    }
}

fn finishes(trace: &Trace) -> Vec<(bool, Term)> {
    trace
        .events
        .iter()
        .filter_map(|event| match event {
            Event::DialFinished { transcript, .. } => Some((true, transcript.clone())),
            Event::ListenFinished { transcript, .. } => Some((false, transcript.clone())),
            _ => None,
        })
        .collect()
}

#[test]
fn honest_run_finishes_with_one_transcript() {
    let trace = execute(&[
        dial(1, 2),
        listen(2, 1, 0),
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        Action::FinishListen { session: 1, ack: 2 },
    ]);
    let finished = finishes(&trace);
    assert_eq!(finished.len(), 2);
    assert!(finished[0].0 && !finished[1].0);
    assert!(finished[0].1 == finished[1].1);
    // The attacker learned every field of the three messages: two, three and one.
    assert_eq!(trace.known.len(), 6);
}

#[test]
fn listener_rejects_wrong_dialer_and_session_finishes_once() {
    let trace = execute(&[
        dial(1, 2),
        // The listener expects participant 3, so the signature of 1 does not verify.
        listen(2, 3, 0),
        listen(2, 1, 0),
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        // A second finish from the same session is refused.
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
    ]);
    let finished = finishes(&trace);
    assert_eq!(finished.len(), 1);
}

#[test]
fn attacker_learns_transcript_only_through_a_leak() {
    let mut actions = vec![
        dial(1, 2),
        listen(2, 1, 0),
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
    ];
    let trace = execute(&actions);
    let transcript = finishes(&trace)[0].1.clone();
    // The listener's signature, the fourth known term, reveals what it signs, but that is not the
    // secret transcript.
    let guess = Recipe::Signed(Box::new(Recipe::Known(3)));
    assert!(derive(&trace.known, &guess).is_some());
    assert!(derive(&trace.known, &guess) != Some(transcript.clone()));
    for recipe in [&guess, &Recipe::Known(4)] {
        assert!(claims::dialer_secrecy(&actions, 2, recipe));
    }
    // A compromise of the listener's session leaks it, as the seventh known term.
    actions.push(Action::CompromiseSession(1));
    let trace = execute(&actions);
    assert!(derive(&trace.known, &Recipe::Known(6)) == Some(transcript));
}

#[test]
fn claims_hold_on_small_runs() {
    let honest = [
        dial(1, 2),
        listen(2, 1, 0),
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        Action::FinishListen { session: 1, ack: 2 },
    ];
    let leaky = [
        Action::CompromiseKey(2),
        dial(1, 2),
        Action::Fresh,
        Action::SendSynAck {
            time_ms: 20,
            epk: Recipe::Ephemeral(Box::new(Recipe::Known(2))),
            sig: Recipe::Known(1),
            confirmation: Recipe::Known(1),
        },
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        Action::CompromiseSession(0),
    ];
    // The attacker re-encodes the dialer's key, which the listener rejects, and answers with a
    // point of small order, which the dialer rejects.
    let malleable = [
        dial(1, 2),
        Action::SendSyn {
            time_ms: 10,
            epk: Recipe::Encode(Box::new(Recipe::Known(0)), 1),
            sig: Recipe::Known(1),
        },
        listen(2, 1, 1),
        Action::SendSynAck {
            time_ms: 20,
            epk: Recipe::LowOrder(0),
            sig: Recipe::Known(1),
            confirmation: Recipe::Known(1),
        },
        Action::FinishDial {
            session: 0,
            syn_ack: 2,
        },
    ];
    let trace = execute(&malleable);
    assert!(finishes(&trace).is_empty());
    assert!(
        !trace
            .events
            .iter()
            .any(|event| matches!(event, Event::ListenAnswered { .. }))
    );
    for actions in [&honest[..], &leaky[..], &malleable[..]] {
        for time in 0..8 {
            assert!(claims::dialer_authentication(actions, time));
            assert!(claims::listener_authentication(actions, time));
            assert!(claims::listener_key_confirmation(actions, time));
            for n in 0..8 {
                let recipe = Recipe::Known(n);
                assert!(claims::dialer_secrecy(actions, time, &recipe));
                assert!(claims::listener_secrecy(actions, time, &recipe));
                assert!(claims::injective_agreement(actions, time, n));
                assert!(claims::erasure(actions, time, n, &recipe));
            }
        }
    }
    for early in [false, true] {
        assert!(claims::handshake_reachable(
            7, early, 1, 2, 10, 0, 100, 20, 0, 100
        ));
        assert!(claims::handshake_completes(
            &Rendered,
            7,
            early,
            1,
            2,
            10,
            Window { start: 0, end: 100 },
            0,
            20,
            Window { start: 0, end: 100 },
            1,
        ));
    }
}

/// What a step did: accepted, or rejected for a reason.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Outcome {
    Accepted,
    Timestamp,
    Signature,
    Ephemeral,
    Confirmation,
}

const fn production(error: &Error) -> Outcome {
    match error {
        Error::InvalidTimestamp(..) => Outcome::Timestamp,
        Error::InvalidSignature => Outcome::Signature,
        Error::InvalidEphemeralKey => Outcome::Ephemeral,
        Error::InvalidConfirmation => Outcome::Confirmation,
    }
}

const fn symbolic(rejection: &Rejection) -> Outcome {
    match rejection {
        Rejection::Timestamp => Outcome::Timestamp,
        Rejection::Signature => Outcome::Signature,
        Rejection::Ephemeral => Outcome::Ephemeral,
        Rejection::Confirmation => Outcome::Confirmation,
    }
}

/// One handshake attempt between participants `dialer` and `listener`, each expecting a peer.
struct Scenario {
    dialer_namespace: u8,
    listener_namespace: u8,
    dialer_v1: bool,
    listener_v1: bool,
    dialer: u64,
    listener: u64,
    dialer_expects: u64,
    listener_expects: u64,
    dialer_now: u64,
    dialer_window: (u64, u64),
    listener_now: u64,
    listener_window: (u64, u64),
}

fn key(participant: u64) -> ed25519::PrivateKey {
    ed25519::PrivateKey::from_seed(participant)
}

const fn version(v1: bool) -> Version {
    if v1 { Version::V1 } else { Version::V0 }
}

/// The outcome of each step that runs, in production.
fn run_production(s: &Scenario) -> Vec<Outcome> {
    let mut rng = test_rng();
    let mut outcomes = Vec::new();
    let (state, syn) = dial_start(
        &mut rng,
        Ctx::new(
            &[s.dialer_namespace],
            s.dialer_now,
            s.dialer_window.0..s.dialer_window.1,
            key(s.dialer),
            key(s.dialer_expects).public_key(),
            version(s.dialer_v1),
        ),
    );
    let (listen_state, syn_ack) = match listen_start(
        &mut rng,
        Ctx::new(
            &[s.listener_namespace],
            s.listener_now,
            s.listener_window.0..s.listener_window.1,
            key(s.listener),
            key(s.listener_expects).public_key(),
            version(s.listener_v1),
        ),
        syn,
    ) {
        Ok(answer) => answer,
        Err(e) => {
            outcomes.push(production(&e));
            return outcomes;
        }
    };
    outcomes.push(Outcome::Accepted);
    let ack = match dial_end(state, syn_ack) {
        Ok((ack, _)) => ack,
        Err(e) => {
            outcomes.push(production(&e));
            return outcomes;
        }
    };
    outcomes.push(Outcome::Accepted);
    outcomes.push(match listen_end(listen_state, ack) {
        Ok(_) => Outcome::Accepted,
        Err(e) => production(&e),
    });
    outcomes
}

/// The outcome of each step that runs, on the hashed instance with a hash without collisions.
fn run_symbolic(s: &Scenario) -> Vec<Outcome> {
    let mut outcomes = Vec::new();
    let hash = &Rendered;
    let terms = Hashed { hash };
    let dialer = Signer(s.dialer);
    let listener = Signer(s.listener);
    let dialer_peer = Keyed {
        hash,
        identity: terms::identity(s.dialer_expects),
    };
    let listener_peer = Keyed {
        hash,
        identity: terms::identity(s.listener_expects),
    };
    let (secret, kept, syn) = rules::dial_start(
        &terms,
        Context {
            early: s.dialer_v1,
            transcript: terms::start(u64::from(s.dialer_namespace), s.dialer_v1),
            now: s.dialer_now,
            window: Window {
                start: s.dialer_window.0,
                end: s.dialer_window.1,
            },
            signer: &dialer,
            peer: &dialer_peer,
        },
        Draw(0),
    );
    let (answered, syn_ack) = match rules::listen_start(
        &terms,
        Context {
            early: s.listener_v1,
            transcript: terms::start(u64::from(s.listener_namespace), s.listener_v1),
            now: s.listener_now,
            window: Window {
                start: s.listener_window.0,
                end: s.listener_window.1,
            },
            signer: &listener,
            peer: &listener_peer,
        },
        Draw(1),
        &syn,
    ) {
        Ok(answer) => answer,
        Err(r) => {
            outcomes.push(symbolic(&r));
            return outcomes;
        }
    };
    outcomes.push(Outcome::Accepted);
    let window = Window {
        start: s.dialer_window.0,
        end: s.dialer_window.1,
    };
    let ack = match rules::dial_end(&terms, secret, kept, &dialer_peer, &window, &syn_ack) {
        Ok((ack, _)) => ack,
        Err(r) => {
            outcomes.push(symbolic(&r));
            return outcomes;
        }
    };
    outcomes.push(Outcome::Accepted);
    outcomes.push(match rules::listen_end(&terms, answered, &ack) {
        Some(_) => Outcome::Accepted,
        None => Outcome::Confirmation,
    });
    outcomes
}

/// Production's public steps and the hashed instance accept and reject the same messages, for
/// the same reason, on every combination of namespaces, versions, expected peers and timestamps
/// below. This checks the glue in `protocol.rs` that the proofs do not cover: the version's flag,
/// the window built from the accepted range, and the mapping of rejections to errors.
#[test]
fn production_and_model_agree() {
    let windows = [(0, 100), (11, 100), (0, 10)];
    let mut runs = 0;
    let mut completed = 0;
    for dialer_namespace in [1, 2] {
        for dialer_v1 in [false, true] {
            for listener_v1 in [false, true] {
                for dialer_expects in [2, 3] {
                    for listener_expects in [1, 3] {
                        for dialer_window in windows {
                            for listener_window in windows {
                                let s = Scenario {
                                    dialer_namespace,
                                    listener_namespace: 1,
                                    dialer_v1,
                                    listener_v1,
                                    dialer: 1,
                                    listener: 2,
                                    dialer_expects,
                                    listener_expects,
                                    dialer_now: 10,
                                    dialer_window,
                                    listener_now: 10,
                                    listener_window,
                                };
                                let model = run_symbolic(&s);
                                assert_eq!(run_production(&s), model);
                                runs += 1;
                                if model.len() == 3 && model[2] == Outcome::Accepted {
                                    completed += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(runs, 288);
    // Both versions complete when everything matches and both timestamps are inside the windows.
    assert_eq!(completed, 2);
}

/// A hash whose digest is the term's rendering, so it has no collisions.
struct Rendered;

impl Hash for Rendered {
    type Digest = Vec<u8>;

    fn hash(&self, value: &Term) -> Vec<u8> {
        format!("{value:?}").into_bytes()
    }
}

/// A hash that maps every term to one digest, so any two different terms collide.
struct Constant;

impl Hash for Constant {
    type Digest = Vec<u8>;

    fn hash(&self, _value: &Term) -> Vec<u8> {
        vec![0]
    }
}

/// The claims about single steps hold on the messages of an honest run, and on those messages
/// with each field replaced, for a hash without collisions and for one where every comparison
/// collides.
#[test]
fn step_claims_hold() {
    step_claims_hold_for(&Rendered);
    step_claims_hold_for(&Constant);
}

fn step_claims_hold_for<H: Hash<Digest = Vec<u8>>>(hash: &H) {
    let window = || Window { start: 0, end: 100 };
    let dialer = Signer(1);
    let listener = Signer(2);
    let terms = Hashed { hash };
    for early in [false, true] {
        let (secret, kept, syn) = rules::dial_start(
            &terms,
            Context {
                early,
                transcript: terms::start(7, early),
                now: 10,
                window: window(),
                signer: &dialer,
                peer: &Keyed {
                    hash,
                    identity: terms::identity(2),
                },
            },
            Draw(0),
        );
        let (_, syn_ack) = rules::listen_start(
            &terms,
            Context {
                early,
                transcript: terms::start(7, early),
                now: 20,
                window: window(),
                signer: &listener,
                peer: &Keyed {
                    hash,
                    identity: terms::identity(1),
                },
            },
            Draw(1),
            &syn,
        )
        .unwrap_or_else(|_| panic!("the listener answers"));
        let syns = [
            rules::Syn {
                time_ms: syn.time_ms,
                epk: syn.epk.clone(),
                sig: syn.sig.clone(),
            },
            rules::Syn {
                time_ms: 200,
                epk: syn.epk.clone(),
                sig: syn.sig.clone(),
            },
            rules::Syn {
                time_ms: syn.time_ms,
                epk: Term::Ephemeral(5, 0),
                sig: syn.sig,
            },
        ];
        let syn_acks = [
            rules::SynAck {
                time_ms: syn_ack.time_ms,
                epk: syn_ack.epk.clone(),
                sig: syn_ack.sig.clone(),
                confirmation: syn_ack.confirmation.clone(),
            },
            rules::SynAck {
                time_ms: 200,
                epk: syn_ack.epk.clone(),
                sig: syn_ack.sig.clone(),
                confirmation: syn_ack.confirmation.clone(),
            },
            rules::SynAck {
                time_ms: syn_ack.time_ms,
                epk: Term::Ephemeral(5, 0),
                sig: syn_ack.sig.clone(),
                confirmation: syn_ack.confirmation.clone(),
            },
            rules::SynAck {
                time_ms: syn_ack.time_ms,
                epk: syn_ack.epk.clone(),
                sig: syn_ack.sig,
                confirmation: hash.hash(&Term::Time(0)),
            },
        ];
        for msg in &syns {
            for expects in [1, 3] {
                let peer = terms::identity(expects);
                assert!(claims::listen_draws_after_verifying(
                    hash,
                    early,
                    terms::start(7, early),
                    20,
                    window(),
                    &listener,
                    &peer,
                    1,
                    msg
                ));
                assert!(claims::listen_accepts_only(
                    hash,
                    early,
                    terms::start(7, early),
                    20,
                    window(),
                    &listener,
                    expects,
                    1,
                    msg
                ));
                assert!(claims::listener_signature_binds(
                    hash,
                    7,
                    early,
                    20,
                    window(),
                    2,
                    &peer,
                    1,
                    msg,
                    7,
                    early,
                    20,
                    window(),
                    2,
                    &peer,
                    1,
                    &syns[0]
                ));
                assert!(claims::roles_sign_different_transcripts(
                    hash,
                    7,
                    early,
                    10,
                    1,
                    &terms::identity(2),
                    0,
                    7,
                    early,
                    20,
                    window(),
                    2,
                    &peer,
                    1,
                    msg
                ));
                assert!(claims::dialer_rejects_other_version(
                    hash,
                    7,
                    early,
                    1,
                    2,
                    10,
                    window(),
                    0,
                    20,
                    window(),
                    1,
                    msg
                ));
            }
        }
        for msg in &syn_acks {
            for expects in [2, 3] {
                assert!(claims::dial_accepts_only(
                    hash,
                    secret,
                    kept.clone(),
                    expects,
                    &window(),
                    msg
                ));
            }
        }
        for other in [false, true] {
            assert!(claims::dialer_signature_binds(
                hash,
                7,
                early,
                10,
                1,
                &terms::identity(2),
                0,
                7,
                other,
                10,
                1,
                &terms::identity(2),
                0
            ));
        }
        assert!(claims::listener_rejects_other_version(
            hash,
            7,
            early,
            1,
            2,
            10,
            0,
            20,
            window(),
            1
        ));
        for epk in [
            Term::Ephemeral(0, 0),
            Term::Ephemeral(0, 1),
            Term::Ephemeral(4, 1),
            Term::LowOrder(0),
            Term::Time(3),
        ] {
            assert!(claims::listener_rejects_reencoded_key(
                hash,
                7,
                early,
                1,
                2,
                10,
                0,
                &epk,
                20,
                window(),
                1
            ));
            let syn = rules::Syn {
                time_ms: 10,
                epk: epk.clone(),
                sig: Term::Signature(Box::new(Term::Key(1)), Box::new(Term::Time(0))),
            };
            let syn_ack = rules::SynAck {
                time_ms: 20,
                epk,
                sig: Term::Signature(Box::new(Term::Key(1)), Box::new(Term::Time(0))),
                confirmation: hash.hash(&Term::Time(0)),
            };
            assert!(claims::steps_reject_low_order(
                hash,
                early,
                terms::start(7, early),
                20,
                window(),
                &listener,
                &terms::identity(1),
                1,
                &syn,
                secret,
                kept.clone(),
                &syn_ack
            ));
        }
    }
}

/// The equivalence of keys: every encoding of a fresh value's key gives the same secret, a point
/// of small order gives none, and a transcript commits the encoding.
#[test]
fn secrets_depend_on_the_class_and_transcripts_on_the_bytes() {
    let keys = [
        Term::Ephemeral(4, 0),
        Term::Ephemeral(4, 9),
        Term::Ephemeral(5, 0),
        Term::LowOrder(0),
        Term::LowOrder(7),
        Term::Time(3),
    ];
    for a in &keys {
        for b in &keys {
            if terms::equivalent(a, b) {
                assert!(terms::shared(2, a) == terms::shared(2, b));
            }
            let mut ta = terms::start(7, true);
            let mut tb = terms::start(7, true);
            Native.ephemeral(&mut ta, a);
            Native.ephemeral(&mut tb, b);
            assert_eq!(ta == tb, a == b);
        }
    }
    assert!(terms::equivalent(&keys[0], &keys[1]));
    assert!(!terms::equivalent(&keys[0], &keys[2]));
    assert!(terms::equivalent(&keys[3], &keys[4]));
    assert!(terms::shared(2, &keys[3]).is_none());
    assert!(terms::shared(2, &keys[0]).is_some());
}

/// X25519 reads several byte strings as one point, as `terms::equivalent` models: it ignores the
/// top bit and reduces a coordinate modulo the field's prime, so re-encoded keys give the same
/// secret; and a point of small order gives the all-zero secret, which production rejects as not
/// contributory.
#[test]
fn x25519_reads_equivalent_keys_as_one_point() {
    let scalar = [7u8; 32];
    let base = x25519_dalek::X25519_BASEPOINT_BYTES;
    let public = x25519_dalek::x25519(scalar, base);
    let other = [11u8; 32];
    let shared = x25519_dalek::x25519(other, public);
    // The top bit set.
    let mut top = public;
    top[31] ^= 0x80;
    assert_ne!(top, public);
    assert_eq!(x25519_dalek::x25519(other, top), shared);
    // The base point's coordinate 9 plus the prime 2^255 - 19, which is 2^255 - 10.
    let mut unreduced = [0xffu8; 32];
    unreduced[0] = 0xf6;
    unreduced[31] = 0x7f;
    assert_eq!(
        x25519_dalek::x25519(other, unreduced),
        x25519_dalek::x25519(other, base)
    );
    // The point of order 1, 0, gives the all-zero secret.
    assert_eq!(x25519_dalek::x25519(other, [0u8; 32]), [0u8; 32]);
}

/// Production and the model both reject a dialer's `Syn` whose key was re-encoded: flipping the
/// top bit of the key keeps its point, so the secret, but changes the bytes the dialer signed.
#[test]
fn production_and_model_reject_reencoded_key() {
    use commonware_codec::{Copying, DecodeExt, Encode};
    for v1 in [false, true] {
        let mut rng = test_rng();
        let (_, syn) = dial_start(
            &mut rng,
            Ctx::new(&[1], 10, 0..100, key(1), key(2).public_key(), version(v1)),
        );
        let mut bytes = syn.encode().to_vec();
        // The key follows the 8 bytes of the timestamp; its last byte holds the top bit.
        bytes[8 + 31] ^= 0x80;
        let reencoded =
            super::super::Syn::<ed25519::Signature>::decode(Copying(bytes.as_slice()))
                .unwrap_or_else(|_| panic!("a re-encoded key decodes"));
        let production_error = listen_start(
            &mut rng,
            Ctx::new(&[1], 10, 0..100, key(2), key(1).public_key(), version(v1)),
            reencoded,
        )
        .err()
        .unwrap_or_else(|| panic!("production rejects a re-encoded key"));

        let hash = &Rendered;
        let terms = Hashed { hash };
        let (_, _, syn) = rules::dial_start(
            &terms,
            Context {
                early: v1,
                transcript: terms::start(1, v1),
                now: 10,
                window: Window { start: 0, end: 100 },
                signer: &Signer(1),
                peer: &Keyed {
                    hash,
                    identity: terms::identity(2),
                },
            },
            Draw(0),
        );
        let reencoded = Syn {
            time_ms: syn.time_ms,
            epk: Term::Ephemeral(0, 1),
            sig: syn.sig,
        };
        assert!(terms::equivalent(&reencoded.epk, &Term::Ephemeral(0, 0)));
        let model_rejection = match rules::listen_start(
            &terms,
            Context {
                early: v1,
                transcript: terms::start(1, v1),
                now: 10,
                window: Window { start: 0, end: 100 },
                signer: &Signer(2),
                peer: &Keyed {
                    hash,
                    identity: terms::identity(1),
                },
            },
            Draw(1),
            &reencoded,
        ) {
            Ok(_) => panic!("the model rejects a re-encoded key"),
            Err(rejection) => rejection,
        };
        assert_eq!(production(&production_error), Outcome::Signature);
        assert_eq!(symbolic(&model_rejection), Outcome::Signature);
    }
}

/// With a hash where every comparison collides, a dialer accepts a `SynAck` signed over a
/// transcript unrelated to its own, and the claim reports the collision instead.
#[test]
fn collisions_are_reported() {
    let hash = &Constant;
    let window = Window { start: 0, end: 100 };
    let kept = terms::start(7, true);
    let forged = rules::SynAck {
        time_ms: 20,
        epk: Term::Ephemeral(1, 0),
        sig: Term::Signature(Box::new(Term::Key(2)), Box::new(Term::Name(9))),
        confirmation: vec![0],
    };
    let accepted = rules::dial_end(
        &Hashed { hash },
        0,
        kept.clone(),
        &Keyed {
            hash,
            identity: terms::identity(2),
        },
        &window,
        &forged,
    );
    assert!(accepted.is_ok());
    assert!(claims::dial_accepts_only(
        hash, 0, kept.clone(), 2, &window, &forged
    ));
    // Without collisions, the same `SynAck` is rejected.
    assert!(
        rules::dial_end(
            &Hashed { hash: &Rendered },
            0,
            kept,
            &Keyed {
                hash: &Rendered,
                identity: terms::identity(2),
            },
            &window,
            &rules::SynAck {
                time_ms: 20,
                epk: Term::Ephemeral(1, 0),
                sig: Term::Signature(Box::new(Term::Key(2)), Box::new(Term::Name(9))),
                confirmation: vec![0],
            },
        )
        .is_err()
    );
}

/// The attacker computes every kind of term from what it knows, and replays and forges messages.
#[test]
fn attacker_builds_terms_and_messages() {
    let known = [Term::Fresh(3), Term::Key(9), terms::identity(2)];
    let k = |n| Box::new(Recipe::Known(n));
    let sign = Recipe::Sign(k(1), Box::new(Recipe::Name(4)));
    let cases = [
        (Recipe::Name(4), Term::Name(4)),
        (Recipe::Version(true), Term::Version(true)),
        (Recipe::Label(8), Term::Label(8)),
        (Recipe::Time(5), Term::Time(5)),
        (Recipe::Identity(2), terms::identity(2)),
        (Recipe::Known(2), terms::identity(2)),
        (Recipe::Signed(Box::new(sign)), Term::Name(4)),
        (Recipe::IdentityOf(k(1)), terms::identity(9)),
        (Recipe::Ephemeral(k(0)), Term::Ephemeral(3, 0)),
        (
            Recipe::Encode(Box::new(Recipe::Ephemeral(k(0))), 6),
            Term::Ephemeral(3, 6),
        ),
        (Recipe::LowOrder(2), Term::LowOrder(2)),
        (
            Recipe::Encode(Box::new(Recipe::LowOrder(2)), 5),
            Term::LowOrder(5),
        ),
        (
            Recipe::Shared(k(0), Box::new(Recipe::Ephemeral(k(0)))),
            Term::Shared(3, 3),
        ),
        (
            Recipe::Shared(
                k(0),
                Box::new(Recipe::Encode(Box::new(Recipe::Ephemeral(k(0))), 6)),
            ),
            Term::Shared(3, 3),
        ),
        (
            Recipe::Commit(Box::new(Recipe::Time(1)), Box::new(Recipe::Time(2))),
            Term::Commit(Box::new(Term::Time(1)), Box::new(Term::Time(2))),
        ),
        (
            Recipe::Code(Box::new(Recipe::Time(1)), Box::new(Recipe::Label(8))),
            Term::Code(Box::new(Term::Time(1)), Box::new(Term::Label(8))),
        ),
    ];
    for (recipe, term) in &cases {
        assert!(derive(&known, recipe) == Some(term.clone()));
    }
    // Nothing opens a key exchange, an exchange with a point of small order gives no secret, and
    // an unknown index computes nothing.
    assert!(derive(&known, &Recipe::Ephemeral(k(2))).is_none());
    assert!(derive(&known, &Recipe::Shared(k(0), Box::new(Recipe::LowOrder(1)))).is_none());
    assert!(derive(&known, &Recipe::Encode(k(2), 1)).is_none());
    assert!(derive(&known, &Recipe::Known(3)).is_none());

    // A replayed `Syn` gets a second answer, and a forged `Ack` and `Syn` are refused.
    let actions = [
        dial(1, 2),
        listen(2, 1, 0),
        Action::SendSyn {
            time_ms: 10,
            epk: Recipe::Known(0),
            sig: Recipe::Known(1),
        },
        listen(2, 1, 2),
        Action::SendAck(Recipe::Known(4)),
        Action::FinishListen { session: 1, ack: 4 },
        Action::SendSyn {
            time_ms: 10,
            epk: Recipe::Known(0),
            sig: Recipe::Known(4),
        },
        listen(2, 1, 5),
        // The listener's failed finish took session 1, so only session 2 leaks.
        Action::CompromiseSession(1),
        Action::CompromiseSession(2),
    ];
    let trace = execute(&actions);
    let answers = trace
        .events
        .iter()
        .filter(|event| matches!(event, Event::ListenAnswered { .. }))
        .count();
    assert_eq!(answers, 2);
    assert!(finishes(&trace).is_empty());
    let leaks = trace
        .events
        .iter()
        .filter(|event| matches!(event, Event::SessionCompromised { owner: 2, .. }))
        .count();
    assert_eq!(leaks, 1);
    for time in 0..trace.events.len() {
        assert!(claims::listener_authentication(&actions, time));
        assert!(claims::listener_key_confirmation(&actions, time));
    }
}

/// With transcripts that do not commit ephemeral keys, a man in the middle impersonates each peer
/// to the other and computes both secret transcripts; the same attack against the symbolic
/// instance of production's steps fails, because the dialer's check of the listener's signature
/// covers the keys. This is the flaw of Dolev and Yao's example of a message and its sender's name
/// encrypted separately; `dialer_authentication` and `dialer_secrecy` rule the attack out for the
/// production steps because they commit the keys that are signed.
#[test]
fn unbound_keys_admit_man_in_the_middle() {
    let window = || Window { start: 0, end: 100 };
    for early in [false, true] {
        assert!(man_in_the_middle(
            &Unbound,
            7,
            early,
            1,
            2,
            10,
            window(),
            20,
            window()
        ));
        assert!(!man_in_the_middle(
            &Native,
            7,
            early,
            1,
            2,
            10,
            window(),
            20,
            window()
        ));
    }
}

/// A deliberately insecure instance: like [`Native`], but a transcript does not commit ephemeral
/// keys, so each key travels beside the message its owner signs rather than inside it. This is
/// the flaw of Dolev and Yao's example of a public-key protocol that encrypts a message and its
/// sender's name separately: what is bound together can be taken apart and recombined.
pub(crate) struct Unbound;

impl Terms for Unbound {
    type Transcript = Term;
    type Confirmation = Term;
    type Ephemeral = Term;
    type Secret = usize;

    fn time(&self, transcript: &mut Term, time_ms: u64) {
        Native.time(transcript, time_ms);
    }

    fn ephemeral(&self, _transcript: &mut Term, _key: &Term) {}

    fn public(&self, secret: &usize) -> Term {
        Native.public(secret)
    }

    fn exchange(&self, transcript: &mut Term, secret: usize, peer: &Term) -> bool {
        Native.exchange(transcript, secret, peer)
    }

    fn confirmation(&self, transcript: &Term, label: &'static [u8]) -> Term {
        Native.confirmation(transcript, label)
    }

    fn same(&self, a: &Term, b: &Term) -> bool {
        Native.same(a, b)
    }
}

/// A man in the middle between a dialer and a listener that run the production steps on
/// `terms`, each expecting the other, with the dialer's ephemeral secret `0` and the listener's
/// `1`. The attacker draws its own secrets `2` and `3` and knows only what it draws and the fields
/// of the messages it intercepts. It forwards the dialer's `Syn` with its own ephemeral key `2`
/// in place of the dialer's, and the listener's `SynAck` with its own key `3` in place of the
/// listener's; it computes both secret transcripts by recipes, and sends each peer a confirmation
/// of its own secret transcript.
///
/// Returns whether the attack succeeds: both peers finish, each believing it talks to the other,
/// with different secret transcripts, both of which the attacker computes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn man_in_the_middle<T>(
    terms: &T,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_window: Window,
    listener_now: u64,
    listener_window: Window,
) -> bool
where
    T: Terms<Transcript = Term, Confirmation = Term, Ephemeral = Term, Secret = usize>,
{
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = terms::identity(dialer);
    let listener_identity = terms::identity(listener);
    let (secret, kept, syn) = rules::dial_start(
        terms,
        Context {
            early,
            transcript: terms::start(namespace, early),
            now: dialer_now,
            window: Window {
                start: dialer_window.start,
                end: dialer_window.end,
            },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(0),
    );

    // The attacker knows the dialer's key and signature and its own two fresh values.
    let mut known = Vec::new();
    known.push(syn.epk.clone());
    known.push(syn.sig.clone());
    known.push(Term::Fresh(2));
    known.push(Term::Fresh(3));
    let forged = Syn {
        time_ms: syn.time_ms,
        epk: match derive(&known, &Recipe::Ephemeral(Box::new(Recipe::Known(2)))) {
            Some(epk) => epk,
            None => return false,
        },
        sig: syn.sig,
    };
    let (answered, syn_ack) = match rules::listen_start(
        terms,
        Context {
            early,
            transcript: terms::start(namespace, early),
            now: listener_now,
            window: listener_window,
            signer: &listener_signer,
            peer: &dialer_identity,
        },
        Draw(1),
        &forged,
    ) {
        Ok(answer) => answer,
        Err(_) => return false,
    };

    // It learns the listener's key, signature and confirmation, at positions 4, 5 and 6.
    known.push(syn_ack.epk.clone());
    known.push(syn_ack.sig.clone());
    known.push(syn_ack.confirmation.clone());
    let k = |n| Box::new(Recipe::Known(n));
    // The dialer's secret transcript: what it signed, with its identity in V0, the listener's
    // timestamp, and the secret of the dialer's key with the attacker's fresh value 3.
    let signed = Recipe::Signed(k(1));
    let dialer_kept = if early {
        signed
    } else {
        Recipe::Commit(Box::new(signed), Box::new(Recipe::Identity(dialer)))
    };
    let dialer_secret = Recipe::Commit(
        Box::new(Recipe::Commit(
            Box::new(dialer_kept),
            Box::new(Recipe::Time(syn_ack.time_ms)),
        )),
        Box::new(Recipe::Shared(k(3), k(0))),
    );
    // The listener's secret transcript: what it signed, and the secret of the listener's key with
    // the attacker's fresh value 2.
    let listener_secret = Recipe::Commit(
        Box::new(Recipe::Signed(k(5))),
        Box::new(Recipe::Shared(k(2), k(4))),
    );
    let (Some(dialer_knows), Some(listener_knows)) = (
        derive(&known, &dialer_secret),
        derive(&known, &listener_secret),
    ) else {
        return false;
    };
    // It confirms each secret transcript under the last byte of production's label for it,
    // `confirmation_l2d` and `confirmation_d2l`, as `Recipe::Code` would, and sends the dialer
    // the ephemeral key of its fresh value 3.
    let forged = SynAck {
        time_ms: syn_ack.time_ms,
        epk: Term::Ephemeral(3, 0),
        sig: syn_ack.sig,
        confirmation: Term::Code(Box::new(dialer_knows.clone()), Box::new(Term::Label(b'd'))),
    };
    let dialed = match rules::dial_end(
        terms,
        secret,
        kept,
        &listener_identity,
        &dialer_window,
        &forged,
    ) {
        Ok((_, dialed)) => dialed,
        Err(_) => return false,
    };
    let to_listener = Term::Code(
        Box::new(listener_knows.clone()),
        Box::new(Term::Label(b'l')),
    );
    let finished = match rules::listen_end(terms, answered, &to_listener) {
        Some(finished) => finished,
        None => return false,
    };
    dialed == dialer_knows && finished == listener_knows && dialed != finished
}
