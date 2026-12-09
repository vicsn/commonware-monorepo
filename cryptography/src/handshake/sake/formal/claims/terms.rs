//! What the claims are stated in: which earlier event a claim asks for, what a signature was made
//! with, and what the attacker computes.

use super::super::{
    super::rules::Window,
    attacker::{Action, Recipe, derive},
    environment::model::{
        symbolic::Term,
        trace::{Event, Trace},
    },
};
use crate::formal_hash::{Hash, same};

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
pub(crate) fn alike<H: Hash<Term>>(hash: &H, a: &Term, b: &Term) -> bool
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
