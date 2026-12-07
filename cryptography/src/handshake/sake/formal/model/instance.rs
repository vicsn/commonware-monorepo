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
        Term::Ephemeral(*secret, 0)
    }

    fn exchange(&self, transcript: &mut Term, secret: usize, peer: &Term) -> bool {
        match terms::shared(secret, peer) {
            Some(shared) => {
                terms::commit(transcript, shared);
                true
            }
            None => false,
        }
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
