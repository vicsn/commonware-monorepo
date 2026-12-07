//! The terms that stand for the values of a handshake. These are the cryptographic assumptions:
//! a term records how a value was computed, and two terms are equal when they were computed the
//! same way, so every function on terms is free. A transcript fixes every packet committed to it,
//! a signature verifies only for the key and message it was made with, and a code is computed only
//! from its transcript and label. The claims about single steps do not compare transcripts and
//! codes as terms but by their digests under any hash, in [`super::hashed`], so for them a
//! transcript need not be fixed by its digest.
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
