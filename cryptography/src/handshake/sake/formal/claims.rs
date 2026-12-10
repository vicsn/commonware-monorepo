//! The claims about the SAKE handshake. Every function here returns `true` on every input, for
//! every implementation of its traits whose functions return; Lean proves it for each function of
//! this module, and fails if one is missing.
//!
//! The steps are production's own: `dial_start`, `listen_start`, `dial_end` and `listen_end` in
//! [`rules`](super::super::rules). The claims about single steps run them on the hashed instance
//! [`Hashed`], for every [`Hash`]: where a hash with collisions could break one, the claim
//! exhibits a collision instead. The claims about runs run them on the symbolic instance of
//! [`super::environment::model::instance`], over the terms of
//! [`super::environment::model::symbolic`], against the attacker of [`super::attacker`].

use super::{
    super::rules::{Context, Syn, Window, dial_end, dial_start, listen_end, listen_start},
    attacker::{Action, Dial, Listen},
    environment::{
        extract::{signed_against, signed_both},
        harness::{
            accepts, dial_checks, dialer_signature, listen_checks, listen_context,
            listener_signature, rejects_syn,
        },
        model::{
            instance::{Draw, Hashed, Keyed, Native, Signer, Unavailable},
            symbolic::{self, Term, equivalent},
            trace::{Event, execute},
        },
    },
};
use crate::formal_hash::{Hash, is_collision};
use terms::{
    Answered, Finished, KeyLeaked, SessionLeaked, Started, alike, both_finished, computes, inside,
    kept_secret, low_order, signed_by, signed_over, too_long, within, witnessed,
};

/// **A listener draws its ephemeral secret only after the dialer's signature verifies.** (Safety.)
/// When a listener rejects a `Syn` for its timestamp or signature, it does so even if drawing a
/// secret panics. So a forged or stale `Syn` costs the listener no draw and no key generation,
/// which bounds the work an attacker forces with `Syn`s it cannot sign. A listener that drew first,
/// as `dial_start` does, reaches the panicking draw on every such `Syn` and breaks the claim.
/// Depends 75% on trusted code (statement 12%, assumptions 56%, plumbing 7%) of 269 lines.
pub(crate) fn listen_draws_after_verifying<H: Hash<Term>>(
    hash: &H,
    input: &inputs::ListenDrawsAfterVerifying,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let peer = Keyed {
        hash,
        identity: input.peer.clone(),
    };
    let terms = Hashed { hash };
    let listen = &input.listen;
    if !rejects_syn(&listen_start(
        &Native,
        &Native,
        &terms,
        listen_context(listen, &peer),
        Draw(listen.fresh),
        &input.msg,
    )) {
        return true;
    }
    rejects_syn(&listen_start(
        &Native,
        &Native,
        &terms,
        listen_context(listen, &peer),
        Unavailable,
        &input.msg,
    ))
}

/// **Honest runs complete.** (Safety and liveness.) When each peer's timestamp is inside the
/// other's window, the four steps accept each other's messages and both peers return the same
/// secret transcript, in either version, from any transcript that both start from, whatever the
/// hash. The claims that limit what a step accepts hold for steps that reject everything; this one
/// rules that out. It pins the result, two equal transcripts, not only that each step returns
/// `Ok`.
/// Depends 58% on trusted code (statement 20%, assumptions 38%, plumbing 0%) of 376 lines.
pub(crate) fn handshake_completes<H: Hash<Term>>(
    hash: &H,
    input: &inputs::HandshakeCompletes,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    if !inside(&input.listener_window, input.dialer_now)
        || !inside(&input.dialer_window, input.listener_now)
    {
        return true;
    }
    let terms = Hashed { hash };
    let dialer_signer = Signer(input.dialer);
    let listener_signer = Signer(input.listener);
    let dialer_identity = Keyed {
        hash,
        identity: symbolic::identity(input.dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: symbolic::identity(input.listener),
    };
    let (secret, kept, syn) = dial_start(
        &Native,
        &Native,
        Context {
            early: input.early,
            transcript: input.transcript.clone(),
            now: input.dialer_now,
            window: &input.dialer_window,
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(input.dialer_secret),
    );
    let (answered, syn_ack) = match listen_start(
        &Native,
        &Native,
        &terms,
        Context {
            early: input.early,
            transcript: input.transcript.clone(),
            now: input.listener_now,
            window: &input.listener_window,
            signer: &listener_signer,
            peer: &dialer_identity,
        },
        Draw(input.listener_secret),
        &syn,
    ) {
        Ok(answer) => answer,
        Err(_) => return false,
    };
    let (ack, dialed) = match dial_end(
        &Native,
        &Native,
        &terms,
        secret,
        kept,
        &listener_identity,
        &input.dialer_window,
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
/// Depends 85% on trusted code (statement 24%, assumptions 55%, plumbing 6%) of 254 lines.
pub(crate) fn dial_accepts_only<H: Hash<Term>>(
    hash: &H,
    input: &inputs::DialAcceptsOnly<H::Digest>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let msg = &input.msg;
    let peer = Keyed {
        hash,
        identity: symbolic::identity(input.listener),
    };
    let bound = inside(&input.window, msg.time_ms)
        && signed_by(&msg.sig, input.listener)
        && (signed_over(&msg.sig, input.listener, &input.transcript)
            || match signed_against(
                &msg.sig,
                dial_checks(&input.transcript, msg.time_ms, &msg.epk),
            ) {
                Some(collision) => is_collision(hash, &collision),
                None => false,
            });
    match dial_end(
        &Native,
        &Native,
        &Hashed { hash },
        input.secret,
        input.transcript.clone(),
        &peer,
        &input.window,
        msg,
    ) {
        Ok(_) => bound,
        Err(_) => true,
    }
}

/// **A listener accepts only a timely `Syn` of the dialer it expects.** (Safety.) A listener that
/// accepts a `Syn` has the timestamp of the `Syn` inside its window, and the `Syn` is signed with
/// the identity key of the dialer it expects. It rules out a listener that answers a `Syn` of
/// another identity or from outside its window, for every hash. A step that skipped the window or
/// verified against a key other than the expected dialer's would break it.
/// Depends 73% on trusted code (statement 16%, assumptions 57%, plumbing 0%) of 254 lines.
pub(crate) fn listen_accepts_only<H: Hash<Term>>(
    hash: &H,
    input: &inputs::ListenAcceptsOnly,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let listen = &input.listen;
    let timely = inside(&listen.window, input.msg.time_ms);
    let peer = Keyed {
        hash,
        identity: symbolic::identity(input.dialer),
    };
    let context = Context {
        early: listen.early,
        transcript: listen.transcript.clone(),
        now: listen.now,
        window: &listen.window,
        signer: &listen.signer,
        peer: &peer,
    };
    match listen_start(
        &Native,
        &Native,
        &Hashed { hash },
        context,
        Draw(listen.fresh),
        &input.msg,
    ) {
        Ok(_) => timely && signed_by(&input.msg.sig, input.dialer),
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
/// Depends 84% on trusted code (statement 19%, assumptions 51%, plumbing 14%) of 270 lines.
pub(crate) fn dialer_signature_binds<H: Hash<Term>>(
    hash: &H,
    input: &inputs::DialerSignatureBinds,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let a = &input.a;
    let b = &input.b;
    let signature = dialer_signature(
        hash,
        a.namespace,
        a.early,
        a.now,
        a.dialer,
        &a.listener,
        a.secret,
    );
    let other = dialer_signature(
        hash,
        b.namespace,
        b.early,
        b.now,
        b.dialer,
        &b.listener,
        b.secret,
    );
    if !alike(hash, &signature, &other)
        || (a.namespace == b.namespace
            && a.early == b.early
            && a.now == b.now
            && a.dialer == b.dialer
            && a.listener == b.listener
            && a.secret == b.secret)
    {
        return true;
    }
    match signed_both(&signature, &other) {
        Some(collision) => is_collision(hash, &collision),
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
/// Depends 80% on trusted code (statement 18%, assumptions 48%, plumbing 14%) of 344 lines.
pub(crate) fn listener_signature_binds<H: Hash<Term>>(
    hash: &H,
    input: &inputs::ListenerSignatureBinds,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let a = &input.a;
    let b = &input.b;
    let signature = listener_signature(
        hash,
        a.namespace,
        a.early,
        a.now,
        &a.window,
        a.listener,
        &a.dialer,
        a.secret,
        &a.msg,
    );
    let other = listener_signature(
        hash,
        b.namespace,
        b.early,
        b.now,
        &b.window,
        b.listener,
        &b.dialer,
        b.secret,
        &b.msg,
    );
    match (signature, other) {
        (Some(signature), Some(other)) => {
            if !alike(hash, &signature, &other)
                || (a.namespace == b.namespace
                    && a.early == b.early
                    && a.now == b.now
                    && a.listener == b.listener
                    && a.dialer == b.dialer
                    && a.secret == b.secret
                    && a.msg.time_ms == b.msg.time_ms
                    && a.msg.epk == b.msg.epk)
            {
                return true;
            }
            match signed_both(&signature, &other) {
                Some(collision) => is_collision(hash, &collision),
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
/// Depends 73% on trusted code (statement 13%, assumptions 41%, plumbing 19%) of 403 lines.
pub(crate) fn roles_sign_different_transcripts<H: Hash<Term>>(
    hash: &H,
    input: &inputs::RolesSignDifferentTranscripts,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let a = &input.a;
    let b = &input.b;
    match listener_signature(
        hash,
        b.namespace,
        b.early,
        b.now,
        &b.window,
        b.listener,
        &b.dialer,
        b.secret,
        &b.msg,
    ) {
        Some(answer) => {
            let signature = dialer_signature(
                hash,
                a.namespace,
                a.early,
                a.now,
                a.dialer,
                &a.listener,
                a.secret,
            );
            if !alike(hash, &signature, &answer) {
                return true;
            }
            match signed_both(&signature, &answer) {
                Some(collision) => is_collision(hash, &collision),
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
/// Depends 77% on trusted code (statement 9%, assumptions 68%, plumbing 0%) of 690 lines.
pub(crate) fn handshake_reachable(input: &inputs::HandshakeReachable) -> bool {
    if !within(input.listener_start, input.listener_end, input.dialer_now)
        || !within(input.dialer_start, input.dialer_end, input.listener_now)
    {
        return true;
    }
    let actions = [
        Action::Dial(Dial {
            dialer: input.dialer,
            listener: input.listener,
            namespace: input.namespace,
            early: input.early,
            now: input.dialer_now,
            start: input.dialer_start,
            end: input.dialer_end,
        }),
        Action::Listen(Listen {
            listener: input.listener,
            dialer: input.dialer,
            namespace: input.namespace,
            early: input.early,
            now: input.listener_now,
            start: input.listener_start,
            end: input.listener_end,
            syn: 0,
        }),
        Action::FinishDial {
            session: 0,
            syn_ack: 1,
        },
        Action::FinishListen { session: 1, ack: 2 },
    ];
    both_finished(&execute(&actions), input.dialer, input.listener)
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
/// Depends 77% on trusted code (statement 9%, assumptions 68%, plumbing 0%) of 687 lines.
pub(crate) fn dialer_authentication(input: &inputs::AtTime) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    if input.time >= trace.events.len() {
        return true;
    }
    match &trace.events[input.time] {
        Event::DialFinished {
            dialer,
            listener,
            transcript,
        } => witnessed(
            &trace.events,
            0,
            input.time,
            &Answered {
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
/// Depends 77% on trusted code (statement 10%, assumptions 67%, plumbing 0%) of 696 lines.
pub(crate) fn listener_authentication(input: &inputs::AtTime) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    if input.time >= trace.events.len() {
        return true;
    }
    match &trace.events[input.time] {
        Event::ListenFinished {
            listener,
            dialer,
            transcript,
        } => witnessed(
            &trace.events,
            0,
            input.time,
            &Started {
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
/// Depends 78% on trusted code (statement 12%, assumptions 66%, plumbing 0%) of 712 lines.
pub(crate) fn dialer_secrecy(input: &inputs::Secrecy) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    if input.time >= trace.events.len() {
        return true;
    }
    match &trace.events[input.time] {
        Event::DialFinished {
            listener,
            transcript,
            ..
        } => kept_secret(&trace, input.time, *listener, transcript, &input.recipe),
        _ => true,
    }
}

/// **A finished listener's transcript stays secret, even after identity keys leak.** (Safety.) On
/// every run, no recipe computes the secret transcript of a finished listener, unless the dialer's
/// identity key leaked before the finish or what one of the two peers kept for this handshake
/// leaked, at any time. As for `dialer_secrecy`, an attacker that computes the transcript reads and
/// forges the listener's traffic. It is stated for every finish of a listener, whether or not its
/// dialer finished, which `dialer_secrecy` does not reach.
/// Depends 78% on trusted code (statement 12%, assumptions 66%, plumbing 0%) of 710 lines.
pub(crate) fn listener_secrecy(input: &inputs::Secrecy) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    if input.time >= trace.events.len() {
        return true;
    }
    match &trace.events[input.time] {
        Event::ListenFinished {
            dialer, transcript, ..
        } => kept_secret(&trace, input.time, *dialer, transcript, &input.recipe),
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
/// Depends 78% on trusted code (statement 12%, assumptions 66%, plumbing 0%) of 715 lines.
pub(crate) fn listener_key_confirmation(input: &inputs::AtTime) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    if input.time >= trace.events.len() {
        return true;
    }
    match &trace.events[input.time] {
        Event::ListenFinished {
            listener,
            dialer,
            transcript,
        } => {
            witnessed(
                &trace.events,
                0,
                input.time,
                &Finished {
                    dialer: *dialer,
                    listener: *listener,
                    transcript: transcript.clone(),
                },
            ) || witnessed(
                &trace.events,
                0,
                input.time,
                &SessionLeaked {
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
/// Depends 76% on trusted code (statement 4%, assumptions 72%, plumbing 0%) of 653 lines.
pub(crate) fn injective_agreement(input: &inputs::InjectiveAgreement) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    let first = input.first;
    let second = input.second;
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
/// Depends 78% on trusted code (statement 13%, assumptions 65%, plumbing 0%) of 724 lines.
pub(crate) fn erasure(input: &inputs::Erasure) -> bool {
    if too_long(&input.schedule) {
        return true;
    }
    let trace = execute(&input.schedule);
    let dialed = input.dialed;
    let answered = input.answered;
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
        &KeyLeaked {
            participant: *listener,
        },
    ) || witnessed(
        &trace.events,
        0,
        both,
        &SessionLeaked {
            transcript: transcript.clone(),
        },
    ) || !computes(&trace.known, &input.recipe, transcript)
}

/// **A listener rejects the other version.** (Safety.) A listener whose version differs from the
/// dialer's rejects the dialer's `Syn`, in the same namespace and with the same identities, because
/// the two versions sign different transcripts; if it accepts, the transcript the dialer signed and
/// the one the listener checked collide. It rules out a handshake whose peers run different
/// versions, so the guarantees of each version describe only its own runs. Its hypothesis is met by
/// every honest dialer, and both the committed version and the place of the dialer's identity keep
/// the two transcripts apart.
/// Depends 69% on trusted code (statement 17%, assumptions 45%, plumbing 7%) of 361 lines.
pub(crate) fn listener_rejects_other_version<H: Hash<Term>>(
    hash: &H,
    input: &inputs::Handshake,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let terms = Hashed { hash };
    let dialer_signer = Signer(input.dialer);
    let listener_signer = Signer(input.listener);
    let dialer_identity = Keyed {
        hash,
        identity: symbolic::identity(input.dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: symbolic::identity(input.listener),
    };
    let (_, _, syn) = dial_start(
        &Native,
        &Native,
        Context {
            early: input.early,
            transcript: symbolic::start(input.namespace, input.early),
            now: input.dialer_now,
            window: &Window { start: 0, end: 0 },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(input.dialer_secret),
    );
    let checked = listen_checks(
        !input.early,
        &symbolic::start(input.namespace, !input.early),
        &listener_signer,
        &dialer_identity.identity,
        &syn,
    );
    let context = Context {
        early: !input.early,
        transcript: symbolic::start(input.namespace, !input.early),
        now: input.listener_now,
        window: &input.listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(
        &Native,
        &Native,
        &terms,
        context,
        Draw(input.listener_secret),
        &syn,
    ) {
        Ok(_) => match signed_against(&syn.sig, checked) {
            Some(collision) => is_collision(hash, &collision),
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
/// Depends 63% on trusted code (statement 18%, assumptions 41%, plumbing 4%) of 395 lines.
pub(crate) fn dialer_rejects_other_version<H: Hash<Term>>(
    hash: &H,
    input: &inputs::DialerRejectsOtherVersion,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let run = &input.handshake;
    let terms = Hashed { hash };
    let dialer_signer = Signer(run.dialer);
    let listener_signer = Signer(run.listener);
    let dialer_identity = Keyed {
        hash,
        identity: symbolic::identity(run.dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: symbolic::identity(run.listener),
    };
    let (secret, kept, _) = dial_start(
        &Native,
        &Native,
        Context {
            early: run.early,
            transcript: symbolic::start(run.namespace, run.early),
            now: run.dialer_now,
            window: &run.dialer_window,
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(run.dialer_secret),
    );
    let context = Context {
        early: !run.early,
        transcript: symbolic::start(run.namespace, !run.early),
        now: run.listener_now,
        window: &run.listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(
        &Native,
        &Native,
        &terms,
        context,
        Draw(run.listener_secret),
        &input.msg,
    ) {
        Ok((_, syn_ack)) => {
            let checked = dial_checks(&kept, syn_ack.time_ms, &syn_ack.epk);
            match dial_end(
                &Native,
                &Native,
                &terms,
                secret,
                kept,
                &listener_identity,
                &run.dialer_window,
                &syn_ack,
            ) {
                Ok(_) => match signed_against(&syn_ack.sig, checked) {
                    Some(collision) => is_collision(hash, &collision),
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
/// Depends 66% on trusted code (statement 17%, assumptions 47%, plumbing 2%) of 305 lines.
pub(crate) fn steps_reject_low_order<H: Hash<Term>>(
    hash: &H,
    input: &inputs::StepsRejectLowOrder<H::Digest>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let listen = &input.listen;
    let terms = Hashed { hash };
    let peer = Keyed {
        hash,
        identity: input.peer.clone(),
    };
    let context = Context {
        early: listen.early,
        transcript: listen.transcript.clone(),
        now: listen.now,
        window: &listen.window,
        signer: &listen.signer,
        peer: &peer,
    };
    if accepts(&listen_start(
        &Native,
        &Native,
        &terms,
        context,
        Draw(listen.fresh),
        &input.syn,
    )) && low_order(&input.syn.epk)
    {
        return false;
    }
    match dial_end(
        &Native,
        &Native,
        &terms,
        input.secret,
        input.kept.clone(),
        &peer,
        &listen.window,
        &input.syn_ack,
    ) {
        Ok(_) => !low_order(&input.syn_ack.epk),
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
/// Depends 70% on trusted code (statement 19%, assumptions 45%, plumbing 6%) of 373 lines.
pub(crate) fn listener_rejects_reencoded_key<H: Hash<Term>>(
    hash: &H,
    input: &inputs::ListenerRejectsReencodedKey,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let run = &input.handshake;
    let terms = Hashed { hash };
    let dialer_signer = Signer(run.dialer);
    let listener_signer = Signer(run.listener);
    let dialer_identity = Keyed {
        hash,
        identity: symbolic::identity(run.dialer),
    };
    let listener_identity = Keyed {
        hash,
        identity: symbolic::identity(run.listener),
    };
    let (_, _, syn) = dial_start(
        &Native,
        &Native,
        Context {
            early: run.early,
            transcript: symbolic::start(run.namespace, run.early),
            now: run.dialer_now,
            window: &Window { start: 0, end: 0 },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(run.dialer_secret),
    );
    if !equivalent(&input.epk, &syn.epk) || input.epk == syn.epk {
        return true;
    }
    let forged = Syn {
        time_ms: syn.time_ms,
        epk: input.epk.clone(),
        sig: syn.sig,
    };
    let checked = listen_checks(
        run.early,
        &symbolic::start(run.namespace, run.early),
        &listener_signer,
        &dialer_identity.identity,
        &forged,
    );
    let context = Context {
        early: run.early,
        transcript: symbolic::start(run.namespace, run.early),
        now: run.listener_now,
        window: &run.listener_window,
        signer: &listener_signer,
        peer: &dialer_identity,
    };
    match listen_start(
        &Native,
        &Native,
        &terms,
        context,
        Draw(run.listener_secret),
        &forged,
    ) {
        Ok(_) => match signed_against(&forged.sig, checked) {
            Some(collision) => is_collision(hash, &collision),
            None => false,
        },
        Err(_) => true,
    }
}

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;
