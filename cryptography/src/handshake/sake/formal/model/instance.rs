//! The symbolic instance of production's traits: transcripts, keys, signatures and fresh values
//! as [`Term`]s. The steps that the claims run are production's own, called on these instances.

use super::{
    super::super::rules::{Fresh, Identity, Peer, Terms},
    terms::{self, Term},
};

/// Transcripts, ephemeral keys and confirmations as terms.
pub(crate) struct Native;

impl Terms for Native {
    type Transcript = Term;
    type Confirmation = Term;
    type Ephemeral = Term;
    type Secret = usize;

    fn time(&self, transcript: &mut Term, time_ms: u64) {
        terms::commit(transcript, Term::Time(time_ms));
    }

    fn ephemeral(&self, transcript: &mut Term, key: &Term) {
        terms::commit(transcript, key.clone());
    }

    fn public(&self, secret: &usize) -> Term {
        Term::Ephemeral(*secret)
    }

    fn exchange(&self, transcript: &mut Term, secret: usize, peer: &Term) -> bool {
        terms::commit(transcript, terms::shared(secret, peer));
        true
    }

    fn confirmation(&self, transcript: &Term, label: &'static [u8]) -> Term {
        Term::Code(Box::new(transcript.clone()), Box::new(terms::label(label)))
    }

    fn same(&self, a: &Term, b: &Term) -> bool {
        *a == *b
    }
}

/// A participant, which commits its identity and signs with its identity key.
pub(crate) struct Signer(pub(crate) u64);

impl Identity<Term> for Signer {
    type Signature = Term;

    fn commit(&self, transcript: &mut Term) {
        terms::commit(transcript, terms::identity(self.0));
    }

    fn sign(&self, transcript: &Term) -> Term {
        Term::Signature(Box::new(Term::Key(self.0)), Box::new(transcript.clone()))
    }
}

/// The identity of a peer is a term: honest identities are `Identity(Key(p))`.
impl Peer<Self> for Term {
    type Signature = Self;

    fn commit(&self, transcript: &mut Self) {
        terms::commit(transcript, self.clone());
    }

    fn verify(&self, transcript: &Self, signature: &Self) -> bool {
        match (self, signature) {
            (Self::Identity(public), Self::Signature(key, message)) => {
                **public == **key && **message == *transcript
            }
            _ => false,
        }
    }
}

/// The fresh value that a step draws, numbered by the run.
pub(crate) struct Draw(pub(crate) usize);

impl Fresh<usize> for Draw {
    fn draw(self) -> usize {
        self.0
    }
}

/// A fresh value that must not be drawn: drawing it panics.
pub(crate) struct Unavailable;

impl Fresh<usize> for Unavailable {
    fn draw(self) -> usize {
        panic!("drew an unavailable fresh value")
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
