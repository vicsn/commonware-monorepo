//! The claims about the SAKE handshake. Every function here returns `true` on every input, for
//! every implementation of its traits whose functions return; Lean proves it for each function of
//! this module, and fails if one is missing.
//!
//! The steps are production's own: `dial_start`, `listen_start`, `dial_end` and `listen_end` in
//! [`rules`](super::super::rules). The claims about single steps run them on the hashed instance
//! of [`super::model::hashed`], for every [`Hash`]: where a hash with collisions could break one,
//! the claim exhibits a collision instead. The claims about runs run them on the symbolic
//! instance of [`super::model::instance`], over the terms of [`super::model::terms`].

use super::{
    super::rules::{Context, Syn, SynAck, Window, dial_end, dial_start, listen_end, listen_start},
    harness::{
        accepts, dial_checks, dialer_signature, listen_checks, listen_rejects_syn,
        listener_signature, rejects_syn, signed_against, signed_both,
    },
    model::{
        self,
        attacker::Recipe,
        hashed::{Hash, Hashed, Keyed},
        instance::{Draw, Signer, Unavailable},
        terms::{Term, equivalent},
        trace::{Action, Event, execute},
    },
};
use terms::{
    Witness, alike, both_finished, computes, copy, inside, is_collision, kept_secret, low_order,
    signed_by, signed_over, too_long, within, witnessed,
};

/// **A listener draws its ephemeral secret only after the dialer's signature verifies.** (Safety.)
/// When a listener rejects a `Syn` for its timestamp or signature, it does so even if drawing a
/// secret panics. So a forged or stale `Syn` costs the listener no draw and no key generation,
/// which bounds the work an attacker forces with `Syn`s it cannot sign. A listener that drew first,
/// as `dial_start` does, reaches the panicking draw on every such `Syn` and breaks the claim.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_draws_after_verifying<H: Hash>(
    hash: &H,
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    if !listen_rejects_syn(
        hash,
        early,
        &transcript,
        now,
        &window,
        signer,
        peer,
        fresh,
        msg,
    ) {
        return true;
    }
    let peer = Keyed {
        hash,
        identity: peer.clone(),
    };
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer: &peer,
    };
    rejects_syn(&listen_start(&Hashed { hash }, context, Unavailable, msg))
}

/// **Honest runs complete.** (Safety and liveness.) When each peer's timestamp is inside the
/// other's window, the four steps accept each other's messages and both peers return the same
/// secret transcript, in either version, whatever the hash. The claims that limit what a step
/// accepts hold for steps that reject everything; this one rules that out. It pins the result, two
/// equal transcripts, not only that each step returns `Ok`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn handshake_completes<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_window: Window,
    dialer_secret: usize,
    listener_now: u64,
    listener_window: Window,
    listener_secret: usize,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    if !inside(&listener_window, dialer_now) || !inside(&dialer_window, listener_now) {
        return true;
    }
    let terms = Hashed { hash };
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = Keyed {
        hash,
        identity: model::terms::identity(dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: model::terms::identity(listener),
    };
    let (secret, kept, syn) = dial_start(
        &terms,
        Context {
            early,
            transcript: model::terms::start(namespace, early),
            now: dialer_now,
            window: copy(&dialer_window),
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(dialer_secret),
    );
    let (answered, syn_ack) = match listen_start(
        &terms,
        Context {
            early,
            transcript: model::terms::start(namespace, early),
            now: listener_now,
            window: listener_window,
            signer: &listener_signer,
            peer: &dialer_identity,
        },
        Draw(listener_secret),
        &syn,
    ) {
        Ok(answer) => answer,
        Err(_) => return false,
    };
    let (ack, dialed) = match dial_end(
        &terms,
        secret,
        kept,
        &listener_identity,
        &dialer_window,
        &syn_ack,
    ) {
        Ok(finish) => finish,
        Err(_) => return false,
    };
    match listen_end(&terms, answered, &ack) {
        Some(finished) => finished == dialed,
        None => false,
    }
}

/// **A dialer accepts only a timely `SynAck` of the listener it expects.** (Safety.) A dialer that
/// accepts a `SynAck` has the timestamp of the `SynAck` inside its window, and the `SynAck` is
/// signed with the identity key of the listener it expects, over a transcript that extends the one
/// the dialer kept or that collides with the one the dialer checked. It rules out a dialer that
/// finishes on an impersonated, stale or unrelated answer, for every hash rather than only the
/// ideal one of `dialer_authentication`. A step that skipped the window, verified against a key
/// other than the expected listener's, or verified over a transcript that drops what the dialer
/// kept would break it.
pub(crate) fn dial_accepts_only<H: Hash>(
    hash: &H,
    secret: usize,
    transcript: Term,
    listener: u64,
    window: &Window,
    msg: &SynAck<Term, Term, H::Digest>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let peer = Keyed {
        hash,
        identity: model::terms::identity(listener),
    };
    let bound = inside(window, msg.time_ms)
        && signed_by(&msg.sig, listener)
        && (signed_over(&msg.sig, listener, &transcript)
            || match signed_against(
                &msg.sig,
                dial_checks(&transcript, msg.time_ms, &msg.epk),
            ) {
                Some(collision) => is_collision(hash, collision),
                None => false,
            });
    match dial_end(&Hashed { hash }, secret, transcript, &peer, window, msg) {
        Ok(_) => bound,
        Err(_) => true,
    }
}

/// **A listener accepts only a timely `Syn` of the dialer it expects.** (Safety.) A listener that
/// accepts a `Syn` has the timestamp of the `Syn` inside its window, and the `Syn` is signed with
/// the identity key of the dialer it expects. It rules out a listener that answers a `Syn` of
/// another identity or from outside its window, for every hash. A step that skipped the window or
/// verified against a key other than the expected dialer's would break it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_accepts_only<H: Hash>(
    hash: &H,
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    dialer: u64,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let timely = inside(&window, msg.time_ms);
    let peer = Keyed {
        hash,
        identity: model::terms::identity(dialer),
    };
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer: &peer,
    };
    match listen_start(&Hashed { hash }, context, Draw(fresh), msg) {
        Ok(_) => timely && signed_by(&msg.sig, dialer),
        Err(_) => true,
    }
}

/// **A dialer's signature binds.** (Safety.) A dialer's signature fixes the namespace, the version,
/// its timestamp, both identities and its ephemeral key: two signatures that a verifier cannot tell
/// apart, of dialers that differ in any of these, yield a collision. Without it an attacker reuses
/// a dialer's signature in another namespace, version or time, toward another listener or with its
/// own ephemeral key, as `unbound_keys_admit_man_in_the_middle` in `tests.rs` does. A transcript
/// that leaves out any of these fields, as `Unbound` leaves out the keys, lets two such dialers
/// sign alike without a collision.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dialer_signature_binds<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    now: u64,
    dialer: u64,
    listener: &Term,
    secret: usize,
    other_namespace: u64,
    other_early: bool,
    other_now: u64,
    other_dialer: u64,
    other_listener: &Term,
    other_secret: usize,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let signature = dialer_signature(hash, namespace, early, now, dialer, listener, secret);
    let other = dialer_signature(
        hash,
        other_namespace,
        other_early,
        other_now,
        other_dialer,
        other_listener,
        other_secret,
    );
    if !alike(hash, &signature, &other)
        || (namespace == other_namespace
            && early == other_early
            && now == other_now
            && dialer == other_dialer
            && *listener == *other_listener
            && secret == other_secret)
    {
        return true;
    }
    match signed_both(&signature, &other) {
        Some(collision) => is_collision(hash, collision),
        None => false,
    }
}

/// **A listener's signature binds.** (Safety.) A listener's signature fixes the namespace, the
/// version, both timestamps, both identities and both ephemeral keys: two signatures that a
/// verifier cannot tell apart, of listeners that differ in any of these, yield a collision. A
/// dialer relies on it when it checks a `SynAck`: the signature fixes the dialer's own key and
/// timestamp as the listener received them, so an attacker cannot replace either key or move the
/// answer to another handshake. A transcript that leaves out the `Syn`'s key, as `Unbound` does,
/// lets two listeners that differ only in it sign alike without a collision.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_signature_binds<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    now: u64,
    window: Window,
    listener: u64,
    dialer: &Term,
    secret: usize,
    msg: &Syn<Term, Term>,
    other_namespace: u64,
    other_early: bool,
    other_now: u64,
    other_window: Window,
    other_listener: u64,
    other_dialer: &Term,
    other_secret: usize,
    other_msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let signature = listener_signature(
        hash, namespace, early, now, window, listener, dialer, secret, msg,
    );
    let other = listener_signature(
        hash,
        other_namespace,
        other_early,
        other_now,
        other_window,
        other_listener,
        other_dialer,
        other_secret,
        other_msg,
    );
    match (signature, other) {
        (Some(signature), Some(other)) => {
            if !alike(hash, &signature, &other)
                || (namespace == other_namespace
                    && early == other_early
                    && now == other_now
                    && listener == other_listener
                    && *dialer == *other_dialer
                    && secret == other_secret
                    && msg.time_ms == other_msg.time_ms
                    && msg.epk == other_msg.epk)
            {
                return true;
            }
            match signed_both(&signature, &other) {
                Some(collision) => is_collision(hash, collision),
                None => false,
            }
        }
        _ => true,
    }
}

/// **The roles sign different transcripts.** (Safety.) No transcript is signed both by a dialer and
/// by a listener: a dialer's signature and a listener's that a verifier cannot tell apart yield a
/// collision. It rules out reflection, where an attacker passes a participant's signature made in
/// one role as that participant's signature in the other. Both roles sign under the same identity
/// key and commit the same kinds of fields, so only the layout of the two transcripts keeps them
/// apart.
#[allow(clippy::too_many_arguments)]
pub(crate) fn roles_sign_different_transcripts<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    now: u64,
    dialer: u64,
    listener: &Term,
    secret: usize,
    other_namespace: u64,
    other_early: bool,
    other_now: u64,
    window: Window,
    other_listener: u64,
    other_dialer: &Term,
    other_secret: usize,
    msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    match listener_signature(
        hash,
        other_namespace,
        other_early,
        other_now,
        window,
        other_listener,
        other_dialer,
        other_secret,
        msg,
    ) {
        Some(answer) => {
            let signature = dialer_signature(hash, namespace, early, now, dialer, listener, secret);
            if !alike(hash, &signature, &answer) {
                return true;
            }
            match signed_both(&signature, &answer) {
                Some(collision) => is_collision(hash, collision),
                None => false,
            }
        }
        None => true,
    }
}

/// **The claims about runs are not empty.** (Liveness.) When each timestamp is inside the other
/// peer's window, the run in which a dialer dials, the listener answers, the dialer finishes and
/// the listener finishes ends with both peers finished with one secret transcript, in either
/// version. Every claim about runs holds vacuously if `execute` never lets a peer finish, for
/// example if the model's actions were wired wrongly; this run shows that it does. It pins the four
/// events and the shared transcript, not only that the run returns.
#[allow(clippy::too_many_arguments)]
pub(crate) fn handshake_reachable(
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_start: u64,
    dialer_end: u64,
    listener_now: u64,
    listener_start: u64,
    listener_end: u64,
) -> bool {
    if !within(listener_start, listener_end, dialer_now)
        || !within(dialer_start, dialer_end, listener_now)
    {
        return true;
    }
    let actions = [
        Action::Dial {
            dialer,
            listener,
            namespace,
            early,
            now: dialer_now,
            start: dialer_start,
            end: dialer_end,
        },
        Action::Listen {
            listener,
            dialer,
            namespace,
            early,
            now: listener_now,
            start: listener_start,
            end: listener_end,
            syn: 0,
        },
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        Action::FinishListen { session: 1, ack: 2 },
    ];
    both_finished(&execute(&actions), dialer, listener)
}

/// **A finished dialer was answered by the listener it expects.** (Safety.) On every run, a dialer
/// that finishes a handshake with a listener and a secret transcript finishes one that this
/// listener answered earlier, for this dialer and with this secret transcript, unless the
/// listener's identity key leaked earlier. The secret transcript fixes the namespace, the version,
/// both identities, both timestamps and both ephemeral keys. It rules out impersonating the
/// listener, or a man in the middle, against an attacker who controls the network and every other
/// key. An honest run meets its hypothesis (`handshake_reachable`), and a listener signature that
/// does not cover the dialer's key breaks it (`unbound_keys_admit_man_in_the_middle` in
/// `tests.rs`).
pub(crate) fn dialer_authentication(actions: &[Action], time: usize) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if time >= trace.events.len() {
        return true;
    }
    match &trace.events[time] {
        Event::DialFinished {
            dialer,
            listener,
            transcript,
        } => witnessed(
            &trace.events,
            0,
            time,
            &Witness::Answered {
                listener: *listener,
                dialer: *dialer,
                transcript: transcript.clone(),
            },
        ),
        _ => true,
    }
}

/// **A finished listener was dialed by the dialer it expects.** (Safety.) On every run, a listener
/// that finishes a handshake with a dialer and a secret transcript finishes one that this dialer
/// started earlier with this listener: the dialer kept a transcript that the listener's extends.
/// This holds unless the dialer's identity key leaked earlier. A replayed `Syn` satisfies it: it
/// rests on the dialer's signature. It rules out impersonating the dialer to a listener. Resting on
/// the signature alone, it holds even when what a peer kept leaked, where
/// `listener_key_confirmation` says nothing.
pub(crate) fn listener_authentication(actions: &[Action], time: usize) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if time >= trace.events.len() {
        return true;
    }
    match &trace.events[time] {
        Event::ListenFinished {
            listener,
            dialer,
            transcript,
        } => witnessed(
            &trace.events,
            0,
            time,
            &Witness::Started {
                dialer: *dialer,
                listener: *listener,
                transcript: transcript.clone(),
            },
        ),
        _ => true,
    }
}

/// **A finished dialer's transcript stays secret, even after identity keys leak.** (Safety.) On
/// every run, no recipe computes the secret transcript of a finished dialer, unless the listener's
/// identity key leaked before the finish or what one of the two peers kept for this handshake
/// leaked, at any time: the dialer's ephemeral secret or the listener's secret transcript. Identity
/// keys that leak after the finish do not reveal it. The secret transcript keys the session, so an
/// attacker that computes it reads and forges the dialer's traffic. The signatures alone do not
/// give it: the secret comes from the exchange of ephemeral keys, which an attacker who later
/// learns both identity keys still cannot compute.
pub(crate) fn dialer_secrecy(actions: &[Action], time: usize, recipe: &Recipe) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if time >= trace.events.len() {
        return true;
    }
    match &trace.events[time] {
        Event::DialFinished {
            listener,
            transcript,
            ..
        } => kept_secret(&trace, time, *listener, transcript, recipe),
        _ => true,
    }
}

/// **A finished listener's transcript stays secret, even after identity keys leak.** (Safety.) On
/// every run, no recipe computes the secret transcript of a finished listener, unless the dialer's
/// identity key leaked before the finish or what one of the two peers kept for this handshake
/// leaked, at any time. As for `dialer_secrecy`, an attacker that computes the transcript reads and
/// forges the listener's traffic. It is stated for every finish of a listener, whether or not its
/// dialer finished, which `dialer_secrecy` does not reach.
pub(crate) fn listener_secrecy(actions: &[Action], time: usize, recipe: &Recipe) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if time >= trace.events.len() {
        return true;
    }
    match &trace.events[time] {
        Event::ListenFinished {
            dialer, transcript, ..
        } => kept_secret(&trace, time, *dialer, transcript, recipe),
        _ => true,
    }
}

/// **A listener finishes only after its dialer finished.** (Safety.) On every run, a listener that
/// finishes a handshake with a dialer and a secret transcript finishes one that this dialer
/// finished earlier with this listener and this secret transcript. This holds unless, before the
/// listener finished, the dialer's identity key leaked or what one of the two peers kept for this
/// handshake leaked. So replaying a `Syn` does not by itself get a listener to finish. In
/// particular, a listener does not finish on its own `SynAck` confirmation sent back as the
/// dialer's `Ack`: the attacker can send that confirmation in any run, and no dialer finished with
/// that transcript. It closes the gap `listener_authentication` leaves, where a replayed `Syn` gets
/// a listener to answer.
pub(crate) fn listener_key_confirmation(actions: &[Action], time: usize) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if time >= trace.events.len() {
        return true;
    }
    match &trace.events[time] {
        Event::ListenFinished {
            listener,
            dialer,
            transcript,
        } => {
            witnessed(
                &trace.events,
                0,
                time,
                &Witness::Finished {
                    dialer: *dialer,
                    listener: *listener,
                    transcript: transcript.clone(),
                },
            ) || witnessed(
                &trace.events,
                0,
                time,
                &Witness::SessionLeaked {
                    transcript: transcript.clone(),
                },
            )
        }
        _ => true,
    }
}

/// **No two finishes of one role share a transcript.** (Safety.) On every run, no two finishes of
/// dialers share a secret transcript, and no two finishes of listeners do, whatever leaked. With
/// `dialer_authentication` and `listener_key_confirmation`, each finish has a matching event of its
/// peer that no other finish shares. It rules out replaying a handshake to make a second session
/// finish with a key already in use. It holds because each session commits an ephemeral key of a
/// fresh secret, even when the attacker replays every message; steps that reused a secret would
/// break it.
pub(crate) fn injective_agreement(actions: &[Action], first: usize, second: usize) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if first >= trace.events.len() || second >= trace.events.len() || first == second {
        return true;
    }
    match (&trace.events[first], &trace.events[second]) {
        (Event::DialFinished { transcript: a, .. }, Event::DialFinished { transcript: b, .. }) => {
            *a != *b
        }
        (
            Event::ListenFinished { transcript: a, .. },
            Event::ListenFinished { transcript: b, .. },
        ) => *a != *b,
        _ => true,
    }
}

/// **A finished handshake stays secret after any later compromise.** (Safety.) On every run, once a
/// dialer and its listener both finished a handshake with one secret transcript, no recipe computes
/// it, unless the listener's identity key leaked before the dialer finished or what one of the two
/// peers kept for this handshake leaked before both finished. A compromise of anything after both
/// finished does not reveal it: each peer's last step takes what it kept, as production's
/// `dial_end` and `listen_end` take it by value. It rules out recovering a finished session's key
/// by compromising either peer later. A model whose last steps borrowed what was kept, leaving it
/// in the session, would break it.
pub(crate) fn erasure(actions: &[Action], dialed: usize, answered: usize, recipe: &Recipe) -> bool {
    if too_long(actions) {
        return true;
    }
    let trace = execute(actions);
    if dialed >= trace.events.len() || answered >= trace.events.len() {
        return true;
    }
    let (
        Event::DialFinished {
            dialer,
            listener,
            transcript,
        },
        Event::ListenFinished {
            listener: l,
            dialer: d,
            transcript: t,
        },
    ) = (&trace.events[dialed], &trace.events[answered])
    else {
        return true;
    };
    if *l != *listener || *d != *dialer || *t != *transcript {
        return true;
    }
    let both = if dialed < answered { answered } else { dialed };
    witnessed(
        &trace.events,
        0,
        dialed,
        &Witness::KeyLeaked {
            participant: *listener,
        },
    ) || witnessed(
        &trace.events,
        0,
        both,
        &Witness::SessionLeaked {
            transcript: transcript.clone(),
        },
    ) || !computes(&trace.known, recipe, transcript)
}

/// **A listener rejects the other version.** (Safety.) A listener whose version differs from the
/// dialer's rejects the dialer's `Syn`, in the same namespace and with the same identities, because
/// the two versions sign different transcripts; if it accepts, the transcript the dialer signed and
/// the one the listener checked collide. It rules out a handshake whose peers run different
/// versions, so the guarantees of each version describe only its own runs. Its hypothesis is met by
/// every honest dialer, and both the committed version and the place of the dialer's identity keep
/// the two transcripts apart.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_rejects_other_version<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_secret: usize,
    listener_now: u64,
    listener_window: Window,
    listener_secret: usize,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let terms = Hashed { hash };
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = Keyed {
        hash,
        identity: model::terms::identity(dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: model::terms::identity(listener),
    };
    let (_, _, syn) = dial_start(
        &terms,
        Context {
            early,
            transcript: model::terms::start(namespace, early),
            now: dialer_now,
            window: Window { start: 0, end: 0 },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(dialer_secret),
    );
    let checked = listen_checks(
        !early,
        &model::terms::start(namespace, !early),
        &listener_signer,
        &dialer_identity.identity,
        &syn,
    );
    let context = Context {
        early: !early,
        transcript: model::terms::start(namespace, !early),
        now: listener_now,
        window: listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(&terms, context, Draw(listener_secret), &syn) {
        Ok(_) => match signed_against(&syn.sig, checked) {
            Some(collision) => is_collision(hash, collision),
            None => false,
        },
        Err(_) => true,
    }
}

/// **A dialer rejects the other version.** (Safety.) A dialer rejects every answer of a listener
/// whose version differs from its own, whatever `Syn` the listener answered; if it accepts, the
/// transcript the listener signed and the one the dialer checked collide. With
/// `listener_rejects_other_version` it rules out a handshake whose peers run different versions, in
/// either direction. It covers every `Syn`, including one the attacker forged for the listener's
/// version, not only the dialer's own.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dialer_rejects_other_version<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_window: Window,
    dialer_secret: usize,
    listener_now: u64,
    listener_window: Window,
    listener_secret: usize,
    msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let terms = Hashed { hash };
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = Keyed {
        hash,
        identity: model::terms::identity(dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: model::terms::identity(listener),
    };
    let (secret, kept, _) = dial_start(
        &terms,
        Context {
            early,
            transcript: model::terms::start(namespace, early),
            now: dialer_now,
            window: copy(&dialer_window),
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(dialer_secret),
    );
    let context = Context {
        early: !early,
        transcript: model::terms::start(namespace, !early),
        now: listener_now,
        window: listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(&terms, context, Draw(listener_secret), msg) {
        Ok((_, syn_ack)) => {
            let checked = dial_checks(&kept, syn_ack.time_ms, &syn_ack.epk);
            match dial_end(
                &terms,
                secret,
                kept,
                &listener_identity,
                &dialer_window,
                &syn_ack,
            ) {
                Ok(_) => match signed_against(&syn_ack.sig, checked) {
                    Some(collision) => is_collision(hash, collision),
                    None => false,
                },
                Err(_) => true,
            }
        }
        Err(_) => true,
    }
}

/// **A peer rejects a key of small order.** (Safety.) A listener that accepts a `Syn` has a
/// dialer's key that is not of small order, in any encoding, and so does a dialer that accepts a
/// `SynAck`: the exchange with it would not be contributory. Such an exchange yields a secret the
/// attacker knows without any secret key, so accepting it hands the attacker the session key. It
/// holds only because both steps reject when `exchange` fails; a step that ignored its result would
/// break it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn steps_reject_low_order<H: Hash>(
    hash: &H,
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    syn: &Syn<Term, Term>,
    secret: usize,
    kept: Term,
    syn_ack: &SynAck<Term, Term, H::Digest>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let terms = Hashed { hash };
    let peer = Keyed {
        hash,
        identity: peer.clone(),
    };
    let dial_window = copy(&window);
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer: &peer,
    };
    if accepts(&listen_start(&terms, context, Draw(fresh), syn)) && low_order(&syn.epk) {
        return false;
    }
    match dial_end(&terms, secret, kept, &peer, &dial_window, syn_ack) {
        Ok(_) => !low_order(&syn_ack.epk),
        Err(_) => true,
    }
}

/// **A listener rejects a re-encoded key.** (Safety.) The key of an honest dialer's `Syn` replaced
/// by an equivalent one with other bytes, which gives the same secret, makes its listener reject
/// the `Syn`: the dialer's signature covers the bytes of its key, not its class. If the listener
/// accepts, the transcript the dialer signed and the one the listener checked collide. The
/// transcript commits the key's bytes, so a listener that accepted other bytes would commit a key
/// the dialer never signed and end with a transcript the dialer does not compute. Since the
/// re-encoded key gives the same secret, only the signature over the bytes stops it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_rejects_reencoded_key<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_secret: usize,
    epk: &Term,
    listener_now: u64,
    listener_window: Window,
    listener_secret: usize,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let terms = Hashed { hash };
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = Keyed {
        hash,
        identity: model::terms::identity(dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: model::terms::identity(listener),
    };
    let (_, _, syn) = dial_start(
        &terms,
        Context {
            early,
            transcript: model::terms::start(namespace, early),
            now: dialer_now,
            window: Window { start: 0, end: 0 },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(dialer_secret),
    );
    if !equivalent(epk, &syn.epk) || *epk == syn.epk {
        return true;
    }
    let forged = Syn {
        time_ms: syn.time_ms,
        epk: epk.clone(),
        sig: syn.sig,
    };
    let checked = listen_checks(
        early,
        &model::terms::start(namespace, early),
        &listener_signer,
        &dialer_identity.identity,
        &forged,
    );
    let context = Context {
        early,
        transcript: model::terms::start(namespace, early),
        now: listener_now,
        window: listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(&terms, context, Draw(listener_secret), &forged) {
        Ok(_) => match signed_against(&forged.sig, checked) {
            Some(collision) => is_collision(hash, collision),
            None => false,
        },
        Err(_) => true,
    }
}

/// What the claims are stated in. A nested module, so that only the claims are functions of
/// [`super::claims`].
pub(crate) mod terms {
    use super::{
        super::model::{
            attacker::{Recipe, derive},
            hashed::{Hash, same},
            terms::Term,
            trace::{Action, Event, Trace},
        },
        Window,
    };

    /// Whether a run of `actions` could teach the attacker more terms than a vector holds: each
    /// action teaches it at most three. Such a list of actions cannot exist in memory; excluding
    /// it keeps a run's lists representable.
    pub(crate) const fn too_long(actions: &[Action]) -> bool {
        actions.len() > usize::MAX / 3
    }

    /// Whether `time_ms` lies in `window`.
    pub(crate) const fn inside(window: &Window, time_ms: u64) -> bool {
        window.start <= time_ms && time_ms < window.end
    }

    /// Whether `time_ms` lies in `start..end`.
    pub(crate) const fn within(start: u64, end: u64, time_ms: u64) -> bool {
        start <= time_ms && time_ms < end
    }

    /// A copy of `window`.
    pub(crate) const fn copy(window: &Window) -> Window {
        Window {
            start: window.start,
            end: window.end,
        }
    }

    /// Whether `signature` was made with the identity key of `participant`.
    pub(crate) fn signed_by(signature: &Term, participant: u64) -> bool {
        match signature {
            Term::Signature(key, _) => **key == Term::Key(participant),
            _ => false,
        }
    }

    /// Whether `signature` was made with the identity key of `participant` over a transcript that
    /// extends `prefix`.
    pub(crate) fn signed_over(signature: &Term, participant: u64, prefix: &Term) -> bool {
        match signature {
            Term::Signature(key, signed) => {
                **key == Term::Key(participant) && extends(signed, prefix)
            }
            _ => false,
        }
    }

    /// Whether `key` is a point of small order, in any encoding.
    pub(crate) const fn low_order(key: &Term) -> bool {
        match key {
            Term::LowOrder(_) => true,
            _ => false,
        }
    }

    /// Whether a verifier cannot tell signatures `a` and `b` apart: they are made with the same
    /// key, and the digests under `hash` of what they sign have the same bytes.
    pub(crate) fn alike<H: Hash>(hash: &H, a: &Term, b: &Term) -> bool
    where
        H::Digest: AsRef<[u8]>,
    {
        match (a, b) {
            (Term::Signature(k, x), Term::Signature(l, y)) => {
                **k == **l && same(&hash.hash(x), &hash.hash(y))
            }
            _ => *a == *b,
        }
    }

    /// Two terms, for a claim to check that they collide.
    pub(crate) struct Collision {
        /// The first term.
        pub(crate) a: Term,
        /// The second term.
        pub(crate) b: Term,
    }

    /// Whether `collision` is a collision of `hash`: two different terms whose digests have the
    /// same bytes.
    pub(crate) fn is_collision<H: Hash>(hash: &H, collision: Collision) -> bool
    where
        H::Digest: AsRef<[u8]>,
    {
        !(collision.a == collision.b) && same(&hash.hash(&collision.a), &hash.hash(&collision.b))
    }

    /// Whether `transcript` is `prefix` with zero or more packets committed after it.
    pub(crate) fn extends(transcript: &Term, prefix: &Term) -> bool {
        if *transcript == *prefix {
            return true;
        }
        match transcript {
            Term::Commit(before, _) => extends(before, prefix),
            _ => false,
        }
    }

    /// Whether the third and fourth events of `trace` are the finishes of `dialer` and
    /// `listener` with one secret transcript.
    pub(crate) fn both_finished(trace: &Trace, dialer: u64, listener: u64) -> bool {
        if trace.events.len() != 4 {
            return false;
        }
        match (&trace.events[2], &trace.events[3]) {
            (
                Event::DialFinished {
                    dialer: d,
                    listener: l,
                    transcript: dialed,
                },
                Event::ListenFinished {
                    listener: l2,
                    dialer: d2,
                    transcript: answered,
                },
            ) => {
                *d == dialer
                    && *l == listener
                    && *l2 == listener
                    && *d2 == dialer
                    && *dialed == *answered
            }
            _ => false,
        }
    }

    /// An earlier event that a claim asks for.
    pub(crate) enum Witness {
        /// `listener` answered `dialer` with the secret `transcript`, or `listener`'s key leaked.
        Answered {
            listener: u64,
            dialer: u64,
            transcript: Term,
        },
        /// `dialer` started a handshake with `listener` and kept a transcript that `transcript`
        /// extends, or `dialer`'s key leaked.
        Started {
            dialer: u64,
            listener: u64,
            transcript: Term,
        },
        /// `dialer` finished a handshake with `listener` and the secret `transcript`, or
        /// `dialer`'s key leaked.
        Finished {
            dialer: u64,
            listener: u64,
            transcript: Term,
        },
        /// The identity key of `participant` leaked.
        KeyLeaked { participant: u64 },
        /// What a peer kept for a handshake leaked, and `transcript` extends what it kept.
        SessionLeaked { transcript: Term },
    }

    /// Whether `event` is what `witness` asks for.
    pub(crate) fn satisfies(event: &Event, witness: &Witness) -> bool {
        match (event, witness) {
            (
                Event::ListenAnswered {
                    listener: l,
                    dialer: d,
                    transcript: t,
                },
                Witness::Answered {
                    listener,
                    dialer,
                    transcript,
                },
            ) => *l == *listener && *d == *dialer && *t == *transcript,
            (Event::KeyCompromised(p), Witness::Answered { listener, .. }) => *p == *listener,
            (
                Event::DialStarted {
                    dialer: d,
                    listener: l,
                    transcript: kept,
                },
                Witness::Started {
                    dialer,
                    listener,
                    transcript,
                },
            ) => *d == *dialer && *l == *listener && extends(transcript, kept),
            (Event::KeyCompromised(p), Witness::Started { dialer, .. }) => *p == *dialer,
            (
                Event::DialFinished {
                    dialer: d,
                    listener: l,
                    transcript: t,
                },
                Witness::Finished {
                    dialer,
                    listener,
                    transcript,
                },
            ) => *d == *dialer && *l == *listener && *t == *transcript,
            (Event::KeyCompromised(p), Witness::Finished { dialer, .. }) => *p == *dialer,
            (Event::KeyCompromised(p), Witness::KeyLeaked { participant }) => *p == *participant,
            (
                Event::SessionCompromised {
                    transcript: kept, ..
                },
                Witness::SessionLeaked { transcript },
            ) => extends(transcript, kept),
            _ => false,
        }
    }

    /// Whether an event at a position in `from..end` satisfies `witness`.
    pub(crate) fn witnessed(events: &[Event], from: usize, end: usize, witness: &Witness) -> bool {
        if from >= end || from >= events.len() {
            return false;
        }
        if satisfies(&events[from], witness) {
            return true;
        }
        witnessed(events, from + 1, end, witness)
    }

    /// Whether `recipe` computes `transcript` from the terms in `known`.
    pub(crate) fn computes(known: &[Term], recipe: &Recipe, transcript: &Term) -> bool {
        match derive(known, recipe) {
            Some(t) => t == *transcript,
            None => false,
        }
    }

    /// Whether the attacker does not compute `transcript` with `recipe`, or the identity key of
    /// `peer` leaked before `time`, or what a peer kept for a handshake that `transcript`
    /// extends leaked.
    pub(crate) fn kept_secret(
        trace: &Trace,
        time: usize,
        peer: u64,
        transcript: &Term,
        recipe: &Recipe,
    ) -> bool {
        witnessed(
            &trace.events,
            0,
            time,
            &Witness::KeyLeaked { participant: peer },
        ) || witnessed(
            &trace.events,
            0,
            trace.events.len(),
            &Witness::SessionLeaked {
                transcript: transcript.clone(),
            },
        ) || !computes(&trace.known, recipe, transcript)
    }
}
