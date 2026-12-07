//! The claims about the SAKE handshake. Every function here returns `true` on every input, for
//! every implementation of its traits whose functions return; Lean proves it for each function of
//! this module, and fails if one is missing.
//!
//! The steps are production's own: `dial_start`, `listen_start`, `dial_end` and `listen_end` in
//! [`rules`](super::super::rules). The claims of P1 hold for every implementation of the
//! production traits. The others run the steps on the symbolic instance of
//! [`super::model::instance`], over the terms of [`super::model::terms`].

use super::{
    super::rules::{
        Context, Fresh, Identity, Peer, Rejection, Syn, SynAck, Terms, Window, dial_end,
        dial_start, listen_end, listen_start,
    },
    harness::{dialer_signature, listen_rejects_syn, listener_signature, rejects_syn},
    model::{
        self,
        attacker::{Recipe, man_in_the_middle},
        instance::{Draw, Native, Signer, Unavailable, Unbound},
        trace::{Action, Event, execute},
        terms::Term,
    },
};
use terms::{
    Witness, both_finished, computes, copy, extends, inside, kept_secret, signed_by, too_long,
    within, witnessed,
};

/// **P1. A listener rejects a timestamp outside its window first.** (Safety.) A listener rejects a
/// `Syn` whose timestamp is outside its window with `Rejection::Timestamp`, for every
/// implementation of the production traits, so before it calls any of them.
pub(crate) fn listen_rejects_outside_window<T, I, P, F>(
    terms: &T,
    context: Context<'_, T::Transcript, I, P>,
    fresh: F,
    msg: &Syn<T::Ephemeral, P::Signature>,
) -> bool
where
    T: Terms,
    I: Identity<T::Transcript>,
    P: Peer<T::Transcript>,
    F: Fresh<T::Secret>,
{
    if inside(&context.window, msg.time_ms) {
        return true;
    }
    match listen_start(terms, context, fresh, msg) {
        Err(Rejection::Timestamp) => true,
        _ => false,
    }
}

/// **P1. A dialer rejects a timestamp outside its window first.** (Safety.) A dialer rejects a
/// `SynAck` whose timestamp is outside its window with `Rejection::Timestamp`, for every
/// implementation of the production traits, so before it calls any of them.
pub(crate) fn dial_rejects_outside_window<T, P>(
    terms: &T,
    secret: T::Secret,
    transcript: T::Transcript,
    peer: &P,
    window: &Window,
    msg: &SynAck<T::Ephemeral, P::Signature, T::Confirmation>,
) -> bool
where
    T: Terms,
    P: Peer<T::Transcript>,
{
    if inside(window, msg.time_ms) {
        return true;
    }
    match dial_end(terms, secret, transcript, peer, window, msg) {
        Err(Rejection::Timestamp) => true,
        _ => false,
    }
}

/// **P1. A listener accepts a timestamp inside its window.** (Safety.) A listener does not reject a
/// `Syn` for its timestamp when the timestamp is inside its window.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_accepts_inside_window(
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool {
    if !inside(&window, msg.time_ms) {
        return true;
    }
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer,
    };
    match listen_start(&Native, context, Draw(fresh), msg) {
        Err(Rejection::Timestamp) => false,
        _ => true,
    }
}

/// **P1. A dialer accepts a timestamp inside its window.** (Safety.) A dialer does not reject a
/// `SynAck` for its timestamp when the timestamp is inside its window.
pub(crate) fn dial_accepts_inside_window(
    secret: usize,
    transcript: Term,
    peer: &Term,
    window: &Window,
    msg: &SynAck<Term, Term, Term>,
) -> bool {
    if !inside(window, msg.time_ms) {
        return true;
    }
    match dial_end(&Native, secret, transcript, peer, window, msg) {
        Err(Rejection::Timestamp) => false,
        _ => true,
    }
}

/// **P2. A listener draws its ephemeral secret only after the dialer's signature verifies.**
/// (Safety.) When a listener rejects a `Syn` for its timestamp or signature, it does so even if
/// drawing a secret panics.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_draws_after_verifying(
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool {
    if !listen_rejects_syn(early, &transcript, now, &window, signer, peer, fresh, msg) {
        return true;
    }
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer,
    };
    rejects_syn(&listen_start(&Native, context, Unavailable, msg))
}

/// **P3. Honest runs complete.** (Safety and liveness.) When each peer's timestamp is inside the
/// other's window, the four steps accept each other's messages and both peers return the same
/// secret transcript, in either version.
#[allow(clippy::too_many_arguments)]
pub(crate) fn handshake_completes(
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
) -> bool {
    if !inside(&listener_window, dialer_now) || !inside(&dialer_window, listener_now) {
        return true;
    }
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = model::terms::identity(dialer);
    let listener_identity = model::terms::identity(listener);
    let (secret, kept, syn) = dial_start(
        &Native,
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
        &Native,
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
        &Native,
        secret,
        kept,
        &listener_identity,
        &dialer_window,
        &syn_ack,
    ) {
        Ok(finish) => finish,
        Err(_) => return false,
    };
    match listen_end(&Native, answered, &ack) {
        Some(finished) => finished == dialed,
        None => false,
    }
}

/// **P4. A dialer accepts only the listener it expects.** (Safety.) A dialer accepts a `SynAck`
/// only if it is signed with the identity key of the listener it expects.
pub(crate) fn dial_accepts_only_listener(
    secret: usize,
    transcript: Term,
    listener: u64,
    window: &Window,
    msg: &SynAck<Term, Term, Term>,
) -> bool {
    if signed_by(&msg.sig, listener) {
        return true;
    }
    let peer = model::terms::identity(listener);
    match dial_end(&Native, secret, transcript, &peer, window, msg) {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// **P4. A listener accepts only the dialer it expects.** (Safety.) A listener accepts a `Syn` only
/// if it is signed with the identity key of the dialer it expects.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_accepts_only_dialer(
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    dialer: u64,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool {
    if signed_by(&msg.sig, dialer) {
        return true;
    }
    let peer = model::terms::identity(dialer);
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer: &peer,
    };
    match listen_start(&Native, context, Draw(fresh), msg) {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// **P4. A listener does not finish on its own confirmation.** (Safety.) Sending a listener's
/// `SynAck` confirmation back as the dialer's `Ack` is rejected.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_rejects_own_confirmation(
    early: bool,
    transcript: Term,
    now: u64,
    window: Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool {
    let context = Context {
        early,
        transcript,
        now,
        window,
        signer,
        peer,
    };
    match listen_start(&Native, context, Draw(fresh), msg) {
        Ok((kept, syn_ack)) => match listen_end(&Native, kept, &syn_ack.confirmation) {
            Some(_) => false,
            None => true,
        },
        Err(_) => true,
    }
}

/// **P4. A dialer rejects a signature of another transcript.** (Safety.) A dialer rejects a
/// `SynAck` with the listener's signature of a transcript that does not extend the one the dialer
/// kept.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dial_rejects_other_transcript(
    secret: usize,
    transcript: Term,
    listener: u64,
    window: &Window,
    time_ms: u64,
    epk: Term,
    signed: Term,
    confirmation: Term,
) -> bool {
    if extends(&signed, &transcript) {
        return true;
    }
    let peer = model::terms::identity(listener);
    let msg = SynAck {
        time_ms,
        epk,
        sig: Term::Signature(Box::new(Term::Key(listener)), Box::new(signed)),
        confirmation,
    };
    match dial_end(&Native, secret, transcript, &peer, window, &msg) {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// **P5. A dialer's signature binds.** (Safety.) A dialer's signature fixes the namespace, the
/// version, its timestamp, both identities and its ephemeral key.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dialer_signature_binds(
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
) -> bool {
    dialer_signature(namespace, early, now, dialer, listener, secret)
        != dialer_signature(
            other_namespace,
            other_early,
            other_now,
            other_dialer,
            other_listener,
            other_secret,
        )
        || (namespace == other_namespace
            && early == other_early
            && now == other_now
            && dialer == other_dialer
            && *listener == *other_listener
            && secret == other_secret)
}

/// **P5. A listener's signature binds.** (Safety.) A listener's signature fixes the namespace, the
/// version, both timestamps, both identities and both ephemeral keys.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_signature_binds(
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
) -> bool {
    let signature =
        listener_signature(namespace, early, now, window, listener, dialer, secret, msg);
    let other = listener_signature(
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
            signature != other
                || (namespace == other_namespace
                    && early == other_early
                    && now == other_now
                    && listener == other_listener
                    && *dialer == *other_dialer
                    && secret == other_secret
                    && msg.time_ms == other_msg.time_ms
                    && msg.epk == other_msg.epk)
        }
        _ => true,
    }
}

/// **P5. The roles sign different transcripts.** (Safety.) No transcript is signed both by a dialer
/// and by a listener.
#[allow(clippy::too_many_arguments)]
pub(crate) fn roles_sign_different_transcripts(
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
) -> bool {
    match listener_signature(
        other_namespace,
        other_early,
        other_now,
        window,
        other_listener,
        other_dialer,
        other_secret,
        msg,
    ) {
        Some(answer) => dialer_signature(namespace, early, now, dialer, listener, secret) != answer,
        None => true,
    }
}

/// **P6. The claims about runs are not empty.** (Liveness.) When each timestamp is inside the other
/// peer's window, the run in which a dialer dials, the listener answers, the dialer finishes and
/// the listener finishes ends with both peers finished with one secret transcript, in either
/// version.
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

/// **P7. Dialer authentication.** (Safety.) On every run, a dialer that finishes a handshake with a
/// listener and a secret transcript finishes one that this listener answered earlier, for this
/// dialer and with this secret transcript, unless the listener's identity key leaked earlier. The
/// secret transcript fixes the namespace, the version, both identities, both timestamps and both
/// ephemeral keys.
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

/// **P8. Listener authentication.** (Safety.) On every run, a listener that finishes a handshake
/// with a dialer and a secret transcript finishes one that this dialer started earlier with this
/// listener: the dialer kept a transcript that the listener's extends. This holds unless the
/// dialer's identity key leaked earlier. A replayed `Syn` satisfies it: it rests on the dialer's
/// signature.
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

/// **P9. Secrecy for the dialer, with forward secrecy.** (Safety.) On every run, no recipe computes
/// the secret transcript of a finished dialer, unless the listener's identity key leaked before the
/// finish or what one of the two peers kept for this handshake leaked, at any time: the dialer's
/// ephemeral secret or the listener's secret transcript. Identity keys that leak after the finish
/// do not reveal it.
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

/// **P9. Secrecy for the listener, with forward secrecy.** (Safety.) On every run, no recipe
/// computes the secret transcript of a finished listener, unless the dialer's identity key leaked
/// before the finish or what one of the two peers kept for this handshake leaked, at any time.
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

/// **P10. Key confirmation for the listener.** (Safety.) On every run, a listener that finishes a
/// handshake with a dialer and a secret transcript finishes one that this dialer finished earlier
/// with this listener and this secret transcript. This holds unless, before the listener finished,
/// the dialer's identity key leaked or what one of the two peers kept for this handshake leaked. So
/// replaying a `Syn` does not by itself get a listener to finish.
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

/// **P11. Injective agreement.** (Safety.) On every run, no two finishes of dialers share a secret
/// transcript, and no two finishes of listeners do, whatever leaked. With P7 and P10, each finish
/// has a matching event of its peer that no other finish shares.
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

/// **P12. Erasure.** (Safety.) On every run, once a dialer and its listener both finished a
/// handshake with one secret transcript, no recipe computes it, unless the listener's identity key
/// leaked before the dialer finished or what one of the two peers kept for this handshake leaked
/// before both finished. A compromise of anything after both finished does not reveal it: each
/// peer's last step takes what it kept, as production's `dial_end` and `listen_end` take it by
/// value.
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

/// **P13. A listener rejects the other version.** (Safety.) A listener whose version differs from
/// the dialer's rejects the dialer's `Syn`, in the same namespace and with the same identities,
/// because the two versions sign different transcripts.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_rejects_other_version(
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_secret: usize,
    listener_now: u64,
    listener_window: Window,
    listener_secret: usize,
) -> bool {
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = model::terms::identity(dialer);
    let listener_identity = model::terms::identity(listener);
    let (_, _, syn) = dial_start(
        &Native,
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
    let context = Context {
        early: !early,
        transcript: model::terms::start(namespace, !early),
        now: listener_now,
        window: listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(&Native, context, Draw(listener_secret), &syn) {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// **P13. A dialer rejects the other version.** (Safety.) A dialer rejects every answer of a
/// listener whose version differs from its own, whatever `Syn` the listener answered.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dialer_rejects_other_version(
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
) -> bool {
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = model::terms::identity(dialer);
    let listener_identity = model::terms::identity(listener);
    let (secret, kept, _) = dial_start(
        &Native,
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
    match listen_start(&Native, context, Draw(listener_secret), msg) {
        Ok((_, syn_ack)) => match dial_end(
            &Native,
            secret,
            kept,
            &listener_identity,
            &dialer_window,
            &syn_ack,
        ) {
            Ok(_) => false,
            Err(_) => true,
        },
        Err(_) => true,
    }
}

/// **An insecure SAKE admits a man in the middle.** (Liveness.) With the deliberately insecure
/// instance [`Unbound`](super::model::instance::Unbound), whose transcripts do not commit ephemeral
/// keys, an attacker in the middle of an honest dialer and listener, who each expect the other and
/// whose timestamps are inside each other's window, gets both to finish with different secret
/// transcripts and computes both: it impersonates each peer to the other and reads what they
/// protect with the transcript. P7 and P9 rule this out for the production steps on the symbolic
/// instance; this claim shows that they depend on the steps committing the keys that are signed,
/// the flaw of Dolev and Yao's example of a message and its sender's name encrypted separately.
#[allow(clippy::too_many_arguments)]
pub(crate) fn unbound_keys_admit_man_in_the_middle(
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_window: Window,
    listener_now: u64,
    listener_window: Window,
) -> bool {
    if !inside(&listener_window, dialer_now) || !inside(&dialer_window, listener_now) {
        return true;
    }
    man_in_the_middle(
        &Unbound,
        namespace,
        early,
        dialer,
        listener,
        dialer_now,
        dialer_window,
        listener_now,
        listener_window,
    )
}

/// What the claims are stated in. A nested module, so that only the claims are functions of
/// [`super::claims`].
pub(crate) mod terms {
    use super::{
        super::{
            model::{
                attacker::{Recipe, derive},
                trace::{Action, Event, Trace},
                terms::Term,
            },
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
