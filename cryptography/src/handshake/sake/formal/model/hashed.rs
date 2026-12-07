//! The hashed instance of production's traits: [`Native`], except that peers compare transcripts
//! and confirmations only by the bytes of their digests under a hash, which may be any function.
//!
//! Production commits every packet to a BLAKE3 transcript, signs the transcript's digest and sends
//! confirmations as digests. A symbolic term records how a value was computed, so the claims about
//! single steps would otherwise assume that two transcripts with equal digests are the same
//! transcript: that the hash has no collisions. Here they assume nothing about the hash. A
//! transcript is still the term of what was committed to it, but a signature verifies when the
//! digest of what it signs has the bytes of the digest of the transcript it is checked against, a
//! confirmation is the digest of a code, and two confirmations are the same when their digests
//! have the same bytes. A claim stated over this instance holds for every [`Hash`] whose
//! functions return, or exhibits a collision: two different terms whose digests have the same
//! bytes.

// Explicit matches and loops keep the code in the subset Aeneas translates.
#![allow(clippy::match_like_matches_macro)]

use super::{
    super::super::rules::{Peer, Terms},
    instance::Native,
    terms::{self, Term},
};

/// A hash of terms: any function from a term to a digest.
pub(crate) trait Hash {
    /// A digest.
    type Digest;

    /// The digest of `value`.
    fn hash(&self, value: &Term) -> Self::Digest;
}

/// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
pub(crate) const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether digests `a` and `b` have the same bytes.
pub(crate) fn same<D: AsRef<[u8]>>(a: &D, b: &D) -> bool {
    bytes_eq(a.as_ref(), b.as_ref())
}

/// Transcripts and ephemeral keys as terms, as in [`Native`], and confirmations as digests under
/// `hash`.
pub(crate) struct Hashed<'a, H> {
    /// The hash.
    pub(crate) hash: &'a H,
}

impl<H: Hash> Terms for Hashed<'_, H>
where
    H::Digest: AsRef<[u8]>,
{
    type Transcript = Term;
    type Confirmation = H::Digest;
    type Ephemeral = Term;
    type Secret = usize;

    fn time(&self, transcript: &mut Term, time_ms: u64) {
        Native.time(transcript, time_ms);
    }

    fn ephemeral(&self, transcript: &mut Term, key: &Term) {
        Native.ephemeral(transcript, key);
    }

    fn public(&self, secret: &usize) -> Term {
        Native.public(secret)
    }

    fn exchange(&self, transcript: &mut Term, secret: usize, peer: &Term) -> bool {
        Native.exchange(transcript, secret, peer)
    }

    fn confirmation(&self, transcript: &Term, label: &'static [u8]) -> H::Digest {
        self.hash.hash(&Native.confirmation(transcript, label))
    }

    fn same(&self, a: &H::Digest, b: &H::Digest) -> bool {
        same(a, b)
    }
}

/// The identity of a peer, whose signatures verify by the digest of what they sign.
pub(crate) struct Keyed<'a, H> {
    /// The hash.
    pub(crate) hash: &'a H,
    /// The identity: honest identities are `Identity(Key(p))`.
    pub(crate) identity: Term,
}

impl<H: Hash> Peer<Term> for Keyed<'_, H>
where
    H::Digest: AsRef<[u8]>,
{
    type Signature = Term;

    fn commit(&self, transcript: &mut Term) {
        terms::commit(transcript, self.identity.clone());
    }

    fn verify(&self, transcript: &Term, signature: &Term) -> bool {
        match (&self.identity, signature) {
            (Term::Identity(public), Term::Signature(key, message)) => {
                **public == **key
                    && same(&self.hash.hash(message), &self.hash.hash(transcript))
            }
            _ => false,
        }
    }
}
