//! Plumbing for the claims: single steps of a peer on the hashed instance, packaged so that a
//! claim can compare what they return, and the searches that find the collisions the claims
//! report. It adds no assumption of its own, and the searches need no review: a claim returns
//! `true` on a collision only if `is_collision` accepts what they find.

use super::{
    super::rules::{self, Context, Rejection, Syn, Window},
    claims::terms::Collision,
    model::{
        hashed::{Hash, Hashed, Keyed},
        instance::{Draw, Signer},
        terms::{self, Term},
    },
};

/// The signature in the `Syn` of a dialer that starts from `namespace`.
pub(crate) fn dialer_signature<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    now: u64,
    dialer: u64,
    listener: &Term,
    secret: usize,
) -> Term
where
    H::Digest: AsRef<[u8]>,
{
    let signer = Signer(dialer);
    let peer = Keyed {
        hash,
        identity: listener.clone(),
    };
    let context = Context {
        early,
        transcript: terms::start(namespace, early),
        now,
        window: Window { start: 0, end: 0 },
        signer: &signer,
        peer: &peer,
    };
    let (_, _, syn) = rules::dial_start(&Hashed { hash }, context, Draw(secret));
    syn.sig
}

/// The signature in the `SynAck` of a listener that starts from `namespace`, if it answers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_signature<H: Hash>(
    hash: &H,
    namespace: u64,
    early: bool,
    now: u64,
    window: Window,
    listener: u64,
    dialer: &Term,
    secret: usize,
    msg: &Syn<Term, Term>,
) -> Option<Term>
where
    H::Digest: AsRef<[u8]>,
{
    let signer = Signer(listener);
    let peer = Keyed {
        hash,
        identity: dialer.clone(),
    };
    let context = Context {
        early,
        transcript: terms::start(namespace, early),
        now,
        window,
        signer: &signer,
        peer: &peer,
    };
    match rules::listen_start(&Hashed { hash }, context, Draw(secret), msg) {
        Ok((_, syn_ack)) => Some(syn_ack.sig),
        Err(_) => None,
    }
}

/// Whether a step accepts.
pub(crate) const fn accepts<A>(result: &Result<A, Rejection>) -> bool {
    match result {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// Whether a listener's first step rejects for the dialer's timestamp or signature.
pub(crate) const fn rejects_syn<A>(result: &Result<A, Rejection>) -> bool {
    match result {
        Err(Rejection::Timestamp) | Err(Rejection::Signature) => true,
        _ => false,
    }
}

/// Whether a listener that draws `fresh` rejects `msg` for its timestamp or signature.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listen_rejects_syn<H: Hash>(
    hash: &H,
    early: bool,
    transcript: &Term,
    now: u64,
    window: &Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool
where
    H::Digest: AsRef<[u8]>,
{
    let peer = Keyed {
        hash,
        identity: peer.clone(),
    };
    let context = Context {
        early,
        transcript: transcript.clone(),
        now,
        window: Window {
            start: window.start,
            end: window.end,
        },
        signer,
        peer: &peer,
    };
    rejects_syn(&rules::listen_start(
        &Hashed { hash },
        context,
        Draw(fresh),
        msg,
    ))
}

/// What `signature` signs, beside `transcript`, if `signature` is a signature.
pub(crate) fn signed_against(signature: &Term, transcript: Term) -> Option<Collision> {
    match signature {
        Term::Signature(_, message) => Some(Collision {
            a: (**message).clone(),
            b: transcript,
        }),
        _ => None,
    }
}

/// What two signatures sign, if both are signatures.
pub(crate) fn signed_both(a: &Term, b: &Term) -> Option<Collision> {
    match (a, b) {
        (Term::Signature(_, x), Term::Signature(_, y)) => Some(Collision {
            a: (**x).clone(),
            b: (**y).clone(),
        }),
        _ => None,
    }
}

/// The transcript against which a dialer that kept `transcript` checks the signature of a
/// `SynAck` with `time_ms` and `epk`.
pub(crate) fn dial_checks(transcript: &Term, time_ms: u64, epk: &Term) -> Term {
    let mut checked = transcript.clone();
    terms::commit(&mut checked, Term::Time(time_ms));
    terms::commit(&mut checked, epk.clone());
    checked
}

/// The transcript against which a listener that starts from `transcript` checks the signature of
/// `msg`, expecting `dialer`.
pub(crate) fn listen_checks(
    early: bool,
    transcript: &Term,
    listener: &Signer,
    dialer: &Term,
    msg: &Syn<Term, Term>,
) -> Term {
    let mut checked = transcript.clone();
    terms::commit(&mut checked, Term::Time(msg.time_ms));
    terms::commit(&mut checked, terms::identity(listener.0));
    if early {
        terms::commit(&mut checked, dialer.clone());
    }
    terms::commit(&mut checked, msg.epk.clone());
    checked
}
