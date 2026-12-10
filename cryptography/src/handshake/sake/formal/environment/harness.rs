//! Plumbing for the claims: single steps of a peer on the hashed instance, packaged so that a
//! claim can compare what they return, and the transcripts a step checks a signature against. It
//! adds no assumption of its own.

use super::{
    super::{
        super::rules::{self, Context, Exchange, Rejection, Syn, SynAck, Window},
        claims::inputs::{DialerRun, ListenStep, ListenerRun},
    },
    model::{
        instance::{Draw, Hashed, Keyed, Native, Signer},
        symbolic::{self, Term},
    },
};
use crate::formal_hash::Hash;

/// The `Syn` of the dialer `run` under the key exchange `kex`.
pub(crate) fn dialer_syn<H: Hash<Term>, K: Exchange<Term, Term, Secret = usize>>(
    hash: &H,
    kex: &K,
    run: &DialerRun,
) -> Syn<Term, Term>
where
    H::Digest: AsRef<[u8]>,
{
    let signer = Signer(run.dialer);
    let peer = Keyed {
        hash,
        identity: run.listener.clone(),
    };
    let context = Context {
        early: run.early,
        transcript: symbolic::start(run.namespace, run.early),
        now: run.now,
        window: &Window { start: 0, end: 0 },
        signer: &signer,
        peer: &peer,
    };
    let (_, _, syn) = rules::dial_start(&Native, kex, context, Draw(run.secret));
    syn
}

/// The `SynAck` of the listener `run` under the key exchange `kex`, if it answers.
pub(crate) fn listener_syn_ack<H: Hash<Term>, K: Exchange<Term, Term, Secret = usize>>(
    hash: &H,
    kex: &K,
    run: &ListenerRun,
) -> Option<SynAck<Term, Term, H::Digest>>
where
    H::Digest: AsRef<[u8]>,
{
    let signer = Signer(run.listener);
    let peer = Keyed {
        hash,
        identity: run.dialer.clone(),
    };
    let context = Context {
        early: run.early,
        transcript: symbolic::start(run.namespace, run.early),
        now: run.now,
        window: &run.window,
        signer: &signer,
        peer: &peer,
    };
    match rules::listen_start(
        &Native,
        kex,
        &Hashed { hash },
        context,
        Draw(run.secret),
        &run.msg,
    ) {
        Ok((_, syn_ack)) => Some(syn_ack),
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

/// The context of the listener step `listen`, expecting `peer`.
pub(crate) fn listen_context<'a, P>(
    listen: &'a ListenStep,
    peer: &'a P,
) -> Context<'a, Term, Signer, P> {
    Context {
        early: listen.early,
        transcript: listen.transcript.clone(),
        now: listen.now,
        window: &listen.window,
        signer: &listen.signer,
        peer,
    }
}

/// The transcript against which a dialer that kept `transcript` checks the signature of a
/// `SynAck` with `time_ms` and `epk`.
pub(crate) fn dial_checks(transcript: &Term, time_ms: u64, epk: &Term) -> Term {
    let mut checked = transcript.clone();
    symbolic::commit(&mut checked, Term::Time(time_ms));
    symbolic::commit(&mut checked, epk.clone());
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
    symbolic::commit(&mut checked, Term::Time(msg.time_ms));
    symbolic::commit(&mut checked, symbolic::identity(listener.0));
    if early {
        symbolic::commit(&mut checked, dialer.clone());
    }
    symbolic::commit(&mut checked, msg.epk.clone());
    checked
}
