//! The symbolic model: the values of a handshake as terms, and what an attacker computes from the
//! terms it knows. The claims in [`super::claims`] are stated over it, so it needs review.
//!
//! A term records how a value was computed. Two terms are equal when they were computed the same
//! way, so every function on terms is free: a transcript fixes every packet committed to it, a
//! signature verifies only for the key and message it was made with, and a code is computed only
//! from its transcript and label.
//!
//! Public values are numbered rather than spelled out: a namespace is `Name(n)`, and a label of a
//! confirmation is its last byte. Production's two labels end in different bytes. Were two labels
//! to share a term, the attacker could only gain from it, so the claims would still hold for
//! production.
//!
//! Diffie-Hellman secrets are fresh values. `Shared` lists the smaller of the two secrets first,
//! so the secret of `a` with the public key of `b` equals that of `b` with the public key of `a`.
//! A shared secret with a value that is not an ephemeral public key is `Exchange`, which only the
//! owner of the secret computes. Every exchange is contributory: low-order points are outside this
//! model, and production rejects them in `SecretKey::exchange`.
//!
//! The attacker is a Dolev-Yao attacker. It knows a list of terms, and [`derive`] computes a term
//! from that list by a [`Recipe`]. It reads every term in the list and every public value, and it
//! builds terms with every constructor whose inputs it knows:
//!
//! | From | It computes |
//! | --- | --- |
//! | a signature | the message it signs |
//! | a key `k` | the identity `Identity(k)` |
//! | a key `k` and a message `m` | the signature `Signature(k, m)` |
//! | a fresh value | its ephemeral public key |
//! | a fresh value and a public value | the secret they share |
//! | a transcript and a packet | the transcript with the packet committed |
//! | a transcript and a label | the code of the label under the transcript |
//!
//! Opening a signature is the only way it takes a term apart: it inverts no hash, code or key
//! exchange. The attacker knows nothing of a run but the list: the runs in
//! [`super::harness`] append to it every field of every message sent and every value that leaks.

// Explicit matches translate directly to the Aeneas models.
#![allow(clippy::match_like_matches_macro, clippy::len_zero)]


/// A value of the handshake, by how it was computed.
#[derive(Clone)]
#[cfg_attr(test, derive(Debug))]
pub(crate) enum Term {
    /// An application namespace.
    Name(u64),
    /// The protocol version: `true` for V1, which commits the dialer's identity before it signs.
    Version(bool),
    /// The label of a confirmation, by its last byte.
    Label(u8),
    /// A timestamp in milliseconds.
    Time(u64),
    /// The fresh value that a run drew `n`-th.
    Fresh(usize),
    /// The identity signing key of a participant.
    Key(u64),
    /// The public identity of a signing key.
    Identity(Box<Self>),
    /// A signature of a message under a signing key. It reveals the message.
    Signature(Box<Self>, Box<Self>),
    /// The ephemeral public key of fresh value `n`.
    Ephemeral(usize),
    /// The secret that two fresh values share, the smaller first.
    Shared(usize, usize),
    /// The secret of fresh value `n` with a public value that is not an ephemeral key.
    Exchange(usize, Box<Self>),
    /// A transcript extended with one packet.
    Commit(Box<Self>, Box<Self>),
    /// The code of a label under a transcript.
    Code(Box<Self>, Box<Self>),
}

/// Equal constructors with equal contents.
impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Name(a), Self::Name(b)) => *a == *b,
            (Self::Version(a), Self::Version(b)) => *a == *b,
            (Self::Label(a), Self::Label(b)) => *a == *b,
            (Self::Time(a), Self::Time(b)) => *a == *b,
            (Self::Fresh(a), Self::Fresh(b)) => *a == *b,
            (Self::Key(a), Self::Key(b)) => *a == *b,
            (Self::Identity(a), Self::Identity(b)) => **a == **b,
            (Self::Signature(a, b), Self::Signature(c, d)) => **a == **c && **b == **d,
            (Self::Ephemeral(a), Self::Ephemeral(b)) => *a == *b,
            (Self::Shared(a, b), Self::Shared(c, d)) => *a == *c && *b == *d,
            (Self::Exchange(a, b), Self::Exchange(c, d)) => *a == *c && **b == **d,
            (Self::Commit(a, b), Self::Commit(c, d)) => **a == **c && **b == **d,
            (Self::Code(a, b), Self::Code(c, d)) => **a == **c && **b == **d,
            _ => false,
        }
    }
}

/// Append `packet` to `transcript`.
pub(crate) fn commit(transcript: &mut Term, packet: Term) {
    let prev = core::mem::replace(transcript, Term::Time(0));
    *transcript = Term::Commit(Box::new(prev), Box::new(packet));
}

/// The secret that fresh value `secret` shares with the public value `peer`.
pub(crate) fn shared(secret: usize, peer: &Term) -> Term {
    match peer {
        Term::Ephemeral(other) => {
            if secret <= *other {
                Term::Shared(secret, *other)
            } else {
                Term::Shared(*other, secret)
            }
        }
        _ => Term::Exchange(secret, Box::new(peer.clone())),
    }
}

/// The transcript that both peers start from: the application namespace, then the version.
pub(crate) fn start(namespace: u64, early: bool) -> Term {
    Term::Commit(
        Box::new(Term::Name(namespace)),
        Box::new(Term::Version(early)),
    )
}

/// The term of a label: its last byte, or 0 if it is empty.
pub(crate) const fn label(label: &[u8]) -> Term {
    if label.len() == 0 {
        Term::Label(0)
    } else {
        Term::Label(label[label.len() - 1])
    }
}

/// The public identity of a participant.
pub(crate) fn identity(participant: u64) -> Term {
    Term::Identity(Box::new(Term::Key(participant)))
}

/// How the attacker computes a term from the terms it knows.
pub(crate) enum Recipe {
    /// A namespace.
    Name(u64),
    /// A version.
    Version(bool),
    /// A label.
    Label(u8),
    /// A timestamp.
    Time(u64),
    /// The public identity of a participant.
    Identity(u64),
    /// The `n`-th known term.
    Known(usize),
    /// The message that a signature signs.
    Signed(Box<Self>),
    /// The public identity of a key.
    IdentityOf(Box<Self>),
    /// A signature of a message under a key.
    Sign(Box<Self>, Box<Self>),
    /// The ephemeral public key of a fresh value.
    Ephemeral(Box<Self>),
    /// The secret that a fresh value shares with a public value.
    Shared(Box<Self>, Box<Self>),
    /// A transcript extended with a packet.
    Commit(Box<Self>, Box<Self>),
    /// The code of a label under a transcript.
    Code(Box<Self>, Box<Self>),
}

/// The term that `recipe` computes from the terms in `known`, if it computes one.
pub(crate) fn derive(known: &[Term], recipe: &Recipe) -> Option<Term> {
    match recipe {
        Recipe::Name(n) => Some(Term::Name(*n)),
        Recipe::Version(v) => Some(Term::Version(*v)),
        Recipe::Label(l) => Some(Term::Label(*l)),
        Recipe::Time(t) => Some(Term::Time(*t)),
        Recipe::Identity(p) => Some(identity(*p)),
        Recipe::Known(n) => {
            if *n < known.len() {
                Some(known[*n].clone())
            } else {
                None
            }
        }
        Recipe::Signed(r) => match derive(known, r) {
            Some(Term::Signature(_, message)) => Some(*message),
            _ => None,
        },
        Recipe::IdentityOf(r) => match derive(known, r) {
            Some(key) => Some(Term::Identity(Box::new(key))),
            None => None,
        },
        Recipe::Sign(k, m) => match (derive(known, k), derive(known, m)) {
            (Some(key), Some(message)) => Some(Term::Signature(Box::new(key), Box::new(message))),
            _ => None,
        },
        Recipe::Ephemeral(r) => match derive(known, r) {
            Some(Term::Fresh(n)) => Some(Term::Ephemeral(n)),
            _ => None,
        },
        Recipe::Shared(s, p) => match (derive(known, s), derive(known, p)) {
            (Some(Term::Fresh(n)), Some(peer)) => Some(shared(n, &peer)),
            _ => None,
        },
        Recipe::Commit(t, p) => match (derive(known, t), derive(known, p)) {
            (Some(transcript), Some(packet)) => {
                Some(Term::Commit(Box::new(transcript), Box::new(packet)))
            }
            _ => None,
        },
        Recipe::Code(t, l) => match (derive(known, t), derive(known, l)) {
            (Some(transcript), Some(label)) => {
                Some(Term::Code(Box::new(transcript), Box::new(label)))
            }
            _ => None,
        },
    }
}
