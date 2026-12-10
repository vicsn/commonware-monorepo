//! What each claim quantifies over besides its hash: one struct per claim, named for it, or for
//! the scenario that claims with the same inputs share. Fields are owned, so that a fuzzer builds
//! a claim's input through the same entry point that Lean quantifies over.

use super::super::{
    super::rules::{Syn, SynAck, Window},
    attacker::{Recipe, Schedule},
    environment::model::{instance::Signer, symbolic::Term},
};

/// An honest dialer and listener in one namespace and version, each with its identity, clock,
/// window and ephemeral secret: the input of `listener_rejects_other_version`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Handshake {
    /// The application namespace.
    pub(crate) namespace: u64,
    /// The dialer's version: `true` for V1.
    pub(crate) early: bool,
    /// The dialer's identity.
    pub(crate) dialer: u64,
    /// The listener's identity.
    pub(crate) listener: u64,
    /// The dialer's clock.
    pub(crate) dialer_now: u64,
    /// The listener timestamps that the dialer accepts.
    pub(crate) dialer_window: Window,
    /// The dialer's ephemeral secret.
    pub(crate) dialer_secret: usize,
    /// The listener's clock.
    pub(crate) listener_now: u64,
    /// The dialer timestamps that the listener accepts.
    pub(crate) listener_window: Window,
    /// The listener's ephemeral secret.
    pub(crate) listener_secret: usize,
}

/// The input of `handshake_completes`: an honest dialer and listener that start from one
/// transcript in one version, each with its identity, clock, window and ephemeral secret.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct HandshakeCompletes {
    /// The transcript that both peers start from.
    pub(crate) transcript: Term,
    /// The version: `true` for V1.
    pub(crate) early: bool,
    /// The dialer's identity.
    pub(crate) dialer: u64,
    /// The listener's identity.
    pub(crate) listener: u64,
    /// The dialer's clock.
    pub(crate) dialer_now: u64,
    /// The listener timestamps that the dialer accepts.
    pub(crate) dialer_window: Window,
    /// The dialer's ephemeral secret.
    pub(crate) dialer_secret: usize,
    /// The listener's clock.
    pub(crate) listener_now: u64,
    /// The dialer timestamps that the listener accepts.
    pub(crate) listener_window: Window,
    /// The listener's ephemeral secret.
    pub(crate) listener_secret: usize,
}

/// The input of `dialer_rejects_other_version`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct DialerRejectsOtherVersion {
    /// The dialer and the listener, which runs the other version.
    pub(crate) handshake: Handshake,
    /// The `Syn` that the listener answers.
    pub(crate) msg: Syn<Term, Term>,
}

/// The input of `listener_rejects_reencoded_key`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenerRejectsReencodedKey {
    /// The dialer and the listener.
    pub(crate) handshake: Handshake,
    /// The key that replaces the one in the dialer's `Syn`.
    pub(crate) epk: Term,
}

/// The input of `handshake_reachable`: an honest dialer and listener, each with its clock and the
/// window `start..end` it accepts.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct HandshakeReachable {
    /// The application namespace.
    pub(crate) namespace: u64,
    /// The version: `true` for V1.
    pub(crate) early: bool,
    /// The dialer's identity.
    pub(crate) dialer: u64,
    /// The listener's identity.
    pub(crate) listener: u64,
    /// The dialer's clock.
    pub(crate) dialer_now: u64,
    /// The first listener timestamp that the dialer accepts.
    pub(crate) dialer_start: u64,
    /// The first listener timestamp after those that the dialer accepts.
    pub(crate) dialer_end: u64,
    /// The listener's clock.
    pub(crate) listener_now: u64,
    /// The first dialer timestamp that the listener accepts.
    pub(crate) listener_start: u64,
    /// The first dialer timestamp after those that the listener accepts.
    pub(crate) listener_end: u64,
}

/// A listener about to run its first step, apart from the peer it expects.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenStep {
    /// The listener's version: `true` for V1.
    pub(crate) early: bool,
    /// The transcript that the listener starts from.
    pub(crate) transcript: Term,
    /// The listener's clock.
    pub(crate) now: u64,
    /// The dialer timestamps that the listener accepts.
    pub(crate) window: Window,
    /// The listener's identity.
    pub(crate) signer: Signer,
    /// The listener's ephemeral secret.
    pub(crate) fresh: usize,
}

/// The input of `listen_draws_after_verifying`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenDrawsAfterVerifying {
    /// The listener.
    pub(crate) listen: ListenStep,
    /// The identity that the listener expects of the dialer.
    pub(crate) peer: Term,
    /// The `Syn` that the listener reads.
    pub(crate) msg: Syn<Term, Term>,
}

/// The input of `listen_accepts_only`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenAcceptsOnly {
    /// The listener.
    pub(crate) listen: ListenStep,
    /// The participant that the listener expects as the dialer.
    pub(crate) dialer: u64,
    /// The `Syn` that the listener reads.
    pub(crate) msg: Syn<Term, Term>,
}

/// The input of `steps_reject_low_order`: a listener's first step and a dialer's last, which
/// expect the same peer and accept the same window.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct StepsRejectLowOrder<D> {
    /// The listener.
    pub(crate) listen: ListenStep,
    /// The identity that both steps expect of their peer.
    pub(crate) peer: Term,
    /// The `Syn` that the listener reads.
    pub(crate) syn: Syn<Term, Term>,
    /// The dialer's ephemeral secret.
    pub(crate) secret: usize,
    /// The transcript that the dialer kept.
    pub(crate) kept: Term,
    /// The `SynAck` that the dialer reads.
    pub(crate) syn_ack: SynAck<Term, Term, D>,
}

/// The input of `dial_accepts_only`: a dialer about to run its last step.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct DialAcceptsOnly<D> {
    /// The dialer's ephemeral secret.
    pub(crate) secret: usize,
    /// The transcript that the dialer kept.
    pub(crate) transcript: Term,
    /// The participant that the dialer expects as the listener.
    pub(crate) listener: u64,
    /// The listener timestamps that the dialer accepts.
    pub(crate) window: Window,
    /// The `SynAck` that the dialer reads.
    pub(crate) msg: SynAck<Term, Term, D>,
}

/// A dialer that starts from a namespace and signs its `Syn`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct DialerRun {
    /// The application namespace.
    pub(crate) namespace: u64,
    /// The version: `true` for V1.
    pub(crate) early: bool,
    /// The dialer's clock.
    pub(crate) now: u64,
    /// The dialer's identity.
    pub(crate) dialer: u64,
    /// The identity that the dialer expects of the listener.
    pub(crate) listener: Term,
    /// The dialer's ephemeral secret.
    pub(crate) secret: usize,
}

/// A listener that starts from a namespace, reads a `Syn` and, if it answers, signs its
/// `SynAck`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenerRun {
    /// The application namespace.
    pub(crate) namespace: u64,
    /// The version: `true` for V1.
    pub(crate) early: bool,
    /// The listener's clock.
    pub(crate) now: u64,
    /// The dialer timestamps that the listener accepts.
    pub(crate) window: Window,
    /// The listener's identity.
    pub(crate) listener: u64,
    /// The identity that the listener expects of the dialer.
    pub(crate) dialer: Term,
    /// The listener's ephemeral secret.
    pub(crate) secret: usize,
    /// The `Syn` that the listener reads.
    pub(crate) msg: Syn<Term, Term>,
}

/// The input of `dialer_signature_binds`: two dialers.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct DialerSignatureBinds {
    /// The first dialer.
    pub(crate) a: DialerRun,
    /// The second dialer.
    pub(crate) b: DialerRun,
}

/// The input of `listener_signature_binds`: two listeners.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct ListenerSignatureBinds {
    /// The first listener.
    pub(crate) a: ListenerRun,
    /// The second listener.
    pub(crate) b: ListenerRun,
}

/// The input of `roles_sign_different_transcripts`: a dialer and a listener.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct RolesSignDifferentTranscripts {
    /// The dialer.
    pub(crate) a: DialerRun,
    /// The listener.
    pub(crate) b: ListenerRun,
}

/// A run and a position in its events: the input of `dialer_authentication`,
/// `listener_authentication` and `listener_key_confirmation`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct AtTime {
    /// The actions of the run.
    pub(crate) schedule: Schedule,
    /// The position of the event that the claim is about.
    pub(crate) time: usize,
}

/// A run, a position in its events and a recipe of the attacker: the input of `dialer_secrecy`
/// and `listener_secrecy`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Secrecy {
    /// The actions of the run.
    pub(crate) schedule: Schedule,
    /// The position of the finish that the claim is about.
    pub(crate) time: usize,
    /// How the attacker tries to compute the finished transcript.
    pub(crate) recipe: Recipe,
}

/// The input of `injective_agreement`: a run and two positions in its events.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct InjectiveAgreement {
    /// The actions of the run.
    pub(crate) schedule: Schedule,
    /// The position of the first finish.
    pub(crate) first: usize,
    /// The position of the second finish.
    pub(crate) second: usize,
}

/// The input of `erasure`: a run, the positions of a dialer's and a listener's finishes, and a
/// recipe of the attacker.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Erasure {
    /// The actions of the run.
    pub(crate) schedule: Schedule,
    /// The position of the dialer's finish.
    pub(crate) dialed: usize,
    /// The position of the listener's finish.
    pub(crate) answered: usize,
    /// How the attacker tries to compute the finished transcript.
    pub(crate) recipe: Recipe,
}
