//! Plumbing for the claims: single steps of a peer on the symbolic instance, packaged so that a
//! claim can compare what they return. It adds no assumption of its own.

use super::{
    super::rules::{self, Context, Rejection, Syn, Window},
    model::{
        instance::{Draw, Native, Signer},
        terms::{self, Term},
    },
};

/// The signature in the `Syn` of a dialer that starts from `namespace`.
pub(crate) fn dialer_signature(
    namespace: u64,
    early: bool,
    now: u64,
    dialer: u64,
    listener: &Term,
    secret: usize,
) -> Term {
    let signer = Signer(dialer);
    let context = Context {
        early,
        transcript: terms::start(namespace, early),
        now,
        window: Window { start: 0, end: 0 },
        signer: &signer,
        peer: listener,
    };
    let (_, _, syn) = rules::dial_start(&Native, context, Draw(secret));
    syn.sig
}

/// The signature in the `SynAck` of a listener that starts from `namespace`, if it answers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn listener_signature(
    namespace: u64,
    early: bool,
    now: u64,
    window: Window,
    listener: u64,
    dialer: &Term,
    secret: usize,
    msg: &Syn<Term, Term>,
) -> Option<Term> {
    let signer = Signer(listener);
    let context = Context {
        early,
        transcript: terms::start(namespace, early),
        now,
        window,
        signer: &signer,
        peer: dialer,
    };
    match rules::listen_start(&Native, context, Draw(secret), msg) {
        Ok((_, syn_ack)) => Some(syn_ack.sig),
        Err(_) => None,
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
pub(crate) fn listen_rejects_syn(
    early: bool,
    transcript: &Term,
    now: u64,
    window: &Window,
    signer: &Signer,
    peer: &Term,
    fresh: usize,
    msg: &Syn<Term, Term>,
) -> bool {
    let context = Context {
        early,
        transcript: transcript.clone(),
        now,
        window: Window {
            start: window.start,
            end: window.end,
        },
        signer,
        peer,
    };
    rejects_syn(&rules::listen_start(&Native, context, Draw(fresh), msg))
}
