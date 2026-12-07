//! The attacker: what it computes from the terms it knows.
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
//! | a fresh value | its ephemeral public key, in encoding 0 |
//! | an ephemeral key or a point of small order | the same point in any encoding |
//! | a fresh value and a public value not of small order | the secret they share |
//! | a transcript and a packet | the transcript with the packet committed |
//! | a transcript and a label | the code of the label under the transcript |
//!
//! It also knows every point of small order, in every encoding. Opening a signature is the only way
//! it takes a term apart: it inverts no hash, code or key exchange. The attacker knows nothing of a
//! run but the list: the runs in [`super::trace`] append to it every field of every message sent
//! and every value that leaks.

use super::terms::{Term, identity, shared};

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
    /// The ephemeral public key of a fresh value, in encoding 0.
    Ephemeral(Box<Self>),
    /// A point of small order, in an encoding.
    LowOrder(u64),
    /// An ephemeral key or a point of small order, in another encoding.
    Encode(Box<Self>, u64),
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
            Some(Term::Fresh(n)) => Some(Term::Ephemeral(n, 0)),
            _ => None,
        },
        Recipe::LowOrder(raw) => Some(Term::LowOrder(*raw)),
        Recipe::Encode(r, raw) => match derive(known, r) {
            Some(Term::Ephemeral(n, _)) => Some(Term::Ephemeral(n, *raw)),
            Some(Term::LowOrder(_)) => Some(Term::LowOrder(*raw)),
            _ => None,
        },
        Recipe::Shared(s, p) => match (derive(known, s), derive(known, p)) {
            (Some(Term::Fresh(n)), Some(peer)) => shared(n, &peer),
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
