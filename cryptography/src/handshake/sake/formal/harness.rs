//! The symbolic instance of production's traits, and runs of production's steps on it against
//! the attacker of [`super::model`]. The claims about runs in [`super::claims`] are stated over
//! what a run records, so this needs review.
//!
//! A run executes a list of actions. The attacker chooses every action: who dials or listens to
//! whom, in which namespace and version, every clock value and window, which message on the
//! network a step reads, and when keys and kept state leak. It also sends messages that it builds
//! from what it knows.
//!
//! A run records what the attacker knows, the network, the events and the sessions. The attacker
//! knows every field of every message sent, by the peers and by itself, and every value that
//! leaked or that it drew, in the order they appeared. The network holds the messages that a
//! step may read. Events hold what the peers logged and when a compromise happened; an event's
//! position in the list is its time. Sessions hold what a peer keeps between its steps. A peer's
//! last step takes its session, as production's `dial_end` and `listen_end` take `DialState` and
//! `ListenState` by value, so a session finishes at most once and a later compromise finds
//! nothing: taking a session appends it to the finished sessions.
//!
//! Every list only grows. Each action appends at most three entries to each list and draws at most
//! one fresh value.

// Explicit matches and index loops translate directly to the Aeneas models.
#![allow(clippy::match_like_matches_macro, clippy::question_mark)]

use super::{
    super::rules::{
        self, Context, Fresh, Identity, Peer, Rejection, Syn, SynAck, Terms, Window,
    },
    model::{self, Term, derive},
};

/// Transcripts, ephemeral keys and confirmations as terms.
pub(crate) struct Native;

impl Terms for Native {
    type Transcript = Term;
    type Confirmation = Term;
    type Ephemeral = Term;
    type Secret = usize;

    fn time(&self, transcript: &mut Term, time_ms: u64) {
        model::commit(transcript, Term::Time(time_ms));
    }

    fn ephemeral(&self, transcript: &mut Term, key: &Term) {
        model::commit(transcript, key.clone());
    }

    fn public(&self, secret: &usize) -> Term {
        Term::Ephemeral(*secret)
    }

    fn exchange(&self, transcript: &mut Term, secret: usize, peer: &Term) -> bool {
        model::commit(transcript, model::shared(secret, peer));
        true
    }

    fn confirmation(&self, transcript: &Term, label: &'static [u8]) -> Term {
        Term::Code(Box::new(transcript.clone()), Box::new(model::label(label)))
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
        model::commit(transcript, model::identity(self.0));
    }

    fn sign(&self, transcript: &Term) -> Term {
        Term::Signature(Box::new(Term::Key(self.0)), Box::new(transcript.clone()))
    }
}

/// The identity of a peer is a term: honest identities are `Identity(Key(p))`.
impl Peer<Self> for Term {
    type Signature = Self;

    fn commit(&self, transcript: &mut Self) {
        model::commit(transcript, self.clone());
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

/// A man in the middle between a dialer and a listener that run the production steps on
/// `terms`, each expecting the other, with the dialer's ephemeral secret `0` and the listener's
/// `1`. The attacker draws its own secrets `2` and `3` and knows only what it draws and the fields
/// of the messages it intercepts. It forwards the dialer's `Syn` with its own ephemeral key `2`
/// in place of the dialer's, and the listener's `SynAck` with its own key `3` in place of the
/// listener's; it computes both secret transcripts by recipes, and sends each peer a confirmation
/// of its own secret transcript.
///
/// Returns whether the attack succeeds: both peers finish, each believing it talks to the other,
/// with different secret transcripts, both of which the attacker computes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn man_in_the_middle<T>(
    terms: &T,
    namespace: u64,
    early: bool,
    dialer: u64,
    listener: u64,
    dialer_now: u64,
    dialer_window: Window,
    listener_now: u64,
    listener_window: Window,
) -> bool
where
    T: Terms<Transcript = Term, Confirmation = Term, Ephemeral = Term, Secret = usize>,
{
    let dialer_signer = Signer(dialer);
    let listener_signer = Signer(listener);
    let dialer_identity = model::identity(dialer);
    let listener_identity = model::identity(listener);
    let (secret, kept, syn) = rules::dial_start(
        terms,
        Context {
            early,
            transcript: model::start(namespace, early),
            now: dialer_now,
            window: Window {
                start: dialer_window.start,
                end: dialer_window.end,
            },
            signer: &dialer_signer,
            peer: &listener_identity,
        },
        Draw(0),
    );

    // The attacker knows the dialer's key and signature and its own two fresh values.
    let mut known = Vec::new();
    known.push(syn.epk.clone());
    known.push(syn.sig.clone());
    known.push(Term::Fresh(2));
    known.push(Term::Fresh(3));
    let forged = Syn {
        time_ms: syn.time_ms,
        epk: match derive(&known, &model::Recipe::Ephemeral(Box::new(model::Recipe::Known(2)))) {
            Some(epk) => epk,
            None => return false,
        },
        sig: syn.sig,
    };
    let (answered, syn_ack) = match rules::listen_start(
        terms,
        Context {
            early,
            transcript: model::start(namespace, early),
            now: listener_now,
            window: listener_window,
            signer: &listener_signer,
            peer: &dialer_identity,
        },
        Draw(1),
        &forged,
    ) {
        Ok(answer) => answer,
        Err(_) => return false,
    };

    // It learns the listener's key, signature and confirmation, at positions 4, 5 and 6.
    known.push(syn_ack.epk.clone());
    known.push(syn_ack.sig.clone());
    known.push(syn_ack.confirmation.clone());
    let k = |n| Box::new(model::Recipe::Known(n));
    // The dialer's secret transcript: what it signed, with its identity in V0, the listener's
    // timestamp, and the secret of the dialer's key with the attacker's fresh value 3.
    let signed = model::Recipe::Signed(k(1));
    let dialer_kept = if early {
        signed
    } else {
        model::Recipe::Commit(Box::new(signed), Box::new(model::Recipe::Identity(dialer)))
    };
    let dialer_secret = model::Recipe::Commit(
        Box::new(model::Recipe::Commit(
            Box::new(dialer_kept),
            Box::new(model::Recipe::Time(syn_ack.time_ms)),
        )),
        Box::new(model::Recipe::Shared(k(3), k(0))),
    );
    // The listener's secret transcript: what it signed, and the secret of the listener's key with
    // the attacker's fresh value 2.
    let listener_secret = model::Recipe::Commit(
        Box::new(model::Recipe::Signed(k(5))),
        Box::new(model::Recipe::Shared(k(2), k(4))),
    );
    let (Some(dialer_knows), Some(listener_knows)) =
        (derive(&known, &dialer_secret), derive(&known, &listener_secret))
    else {
        return false;
    };
    // It confirms each secret transcript under the last byte of production's label for it,
    // `confirmation_l2d` and `confirmation_d2l`, as `Recipe::Code` would, and sends the dialer
    // the ephemeral key of its fresh value 3.
    let forged = SynAck {
        time_ms: syn_ack.time_ms,
        epk: Term::Ephemeral(3),
        sig: syn_ack.sig,
        confirmation: Term::Code(
            Box::new(dialer_knows.clone()),
            Box::new(Term::Label(b'd')),
        ),
    };
    let dialed = match rules::dial_end(
        terms,
        secret,
        kept,
        &listener_identity,
        &dialer_window,
        &forged,
    ) {
        Ok((_, dialed)) => dialed,
        Err(_) => return false,
    };
    let to_listener = Term::Code(Box::new(listener_knows.clone()), Box::new(Term::Label(b'l')));
    let finished = match rules::listen_end(terms, answered, &to_listener) {
        Some(finished) => finished,
        None => return false,
    };
    dialed == dialer_knows && finished == listener_knows && dialed != finished
}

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
        transcript: model::start(namespace, early),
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
        transcript: model::start(namespace, early),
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

/// A message on the network.
pub(crate) enum Message {
    /// A dialer's first message.
    Syn(Syn<Term, Term>),
    /// A listener's answer.
    SynAck(SynAck<Term, Term, Term>),
    /// A dialer's confirmation.
    Ack(Term),
}

/// What a peer logged, or a compromise.
pub(crate) enum Event {
    /// A dialer started a handshake with a listener and kept a transcript.
    DialStarted {
        dialer: u64,
        listener: u64,
        transcript: Term,
    },
    /// A listener answered a dialer and kept a secret transcript.
    ListenAnswered {
        listener: u64,
        dialer: u64,
        transcript: Term,
    },
    /// A dialer finished a handshake with a listener and returned a secret transcript.
    DialFinished {
        dialer: u64,
        listener: u64,
        transcript: Term,
    },
    /// A listener finished a handshake with a dialer and returned a secret transcript.
    ListenFinished {
        listener: u64,
        dialer: u64,
        transcript: Term,
    },
    /// The identity key of a participant leaked.
    KeyCompromised(u64),
    /// What a participant kept for a handshake leaked. `transcript` is the transcript it kept.
    SessionCompromised { owner: u64, transcript: Term },
}

/// What a peer keeps between its steps.
pub(crate) enum Session {
    /// A dialer waiting for an answer: its ephemeral secret, the transcript it kept and its window.
    Dialer {
        dialer: u64,
        listener: u64,
        secret: usize,
        transcript: Term,
        start: u64,
        end: u64,
    },
    /// A listener waiting for a confirmation: its secret transcript.
    Listener {
        listener: u64,
        dialer: u64,
        transcript: Term,
    },
}

/// The state of a run.
pub(crate) struct World {
    /// Every term the attacker knows, in the order it learned them.
    pub(crate) known: Vec<Term>,
    /// Every message sent, in order.
    pub(crate) network: Vec<Message>,
    /// Every logged event, in order.
    pub(crate) events: Vec<Event>,
    /// What the peers keep, by the order in which their first steps ran.
    pub(crate) sessions: Vec<Session>,
    /// The sessions that a last step took, in order.
    pub(crate) finished: Vec<usize>,
    /// The number of fresh values drawn so far.
    pub(crate) fresh: usize,
}

/// What the attacker does next, or which step of a peer it runs.
pub(crate) enum Action {
    /// Draw a fresh value and learn it.
    Fresh,
    /// Learn the identity key of a participant.
    CompromiseKey(u64),
    /// Learn what the `n`-th session keeps: a dialer's ephemeral secret or a listener's secret
    /// transcript.
    CompromiseSession(usize),
    /// Send a `Syn` built from recipes.
    SendSyn {
        time_ms: u64,
        epk: model::Recipe,
        sig: model::Recipe,
    },
    /// Send a `SynAck` built from recipes.
    SendSynAck {
        time_ms: u64,
        epk: model::Recipe,
        sig: model::Recipe,
        confirmation: model::Recipe,
    },
    /// Send an `Ack` built from a recipe.
    SendAck(model::Recipe),
    /// A dialer starts a handshake with a listener.
    Dial {
        dialer: u64,
        listener: u64,
        namespace: u64,
        early: bool,
        now: u64,
        start: u64,
        end: u64,
    },
    /// A listener answers the `Syn` at position `syn` of the network.
    Listen {
        listener: u64,
        dialer: u64,
        namespace: u64,
        early: bool,
        now: u64,
        start: u64,
        end: u64,
        syn: usize,
    },
    /// The dialer of session `session` reads the `SynAck` at position `syn_ack`.
    FinishDial { session: usize, syn_ack: usize },
    /// The listener of session `session` reads the `Ack` at position `ack`.
    FinishListen { session: usize, ack: usize },
}

/// A copy of a `Syn`.
fn copy_syn(msg: &Syn<Term, Term>) -> Syn<Term, Term> {
    Syn {
        time_ms: msg.time_ms,
        epk: msg.epk.clone(),
        sig: msg.sig.clone(),
    }
}

/// A copy of a `SynAck`.
fn copy_syn_ack(msg: &SynAck<Term, Term, Term>) -> SynAck<Term, Term, Term> {
    SynAck {
        time_ms: msg.time_ms,
        epk: msg.epk.clone(),
        sig: msg.sig.clone(),
        confirmation: msg.confirmation.clone(),
    }
}

/// Send `message`: the attacker learns each of its fields, and a step may read it.
fn send(world: &mut World, message: Message) {
    match &message {
        Message::Syn(msg) => {
            world.known.push(msg.epk.clone());
            world.known.push(msg.sig.clone());
        }
        Message::SynAck(msg) => {
            world.known.push(msg.epk.clone());
            world.known.push(msg.sig.clone());
            world.known.push(msg.confirmation.clone());
        }
        Message::Ack(confirmation) => world.known.push(confirmation.clone()),
    }
    world.network.push(message);
}

/// Draw the next fresh value.
const fn draw(world: &mut World) -> usize {
    let n = world.fresh;
    world.fresh = n + 1;
    n
}

/// A dialer starts: it runs `dial_start`, logs the start, keeps its session and sends the `Syn`.
#[allow(clippy::too_many_arguments)]
fn dial(
    world: &mut World,
    dialer: u64,
    listener: u64,
    namespace: u64,
    early: bool,
    now: u64,
    start: u64,
    end: u64,
) {
    let signer = Signer(dialer);
    let peer = model::identity(listener);
    let fresh = draw(world);
    let context = Context {
        early,
        transcript: model::start(namespace, early),
        now,
        window: Window { start, end },
        signer: &signer,
        peer: &peer,
    };
    let (secret, transcript, syn) = rules::dial_start(&Native, context, Draw(fresh));
    world.events.push(Event::DialStarted {
        dialer,
        listener,
        transcript: transcript.clone(),
    });
    world.sessions.push(Session::Dialer {
        dialer,
        listener,
        secret,
        transcript,
        start,
        end,
    });
    send(world, Message::Syn(syn));
}

/// A listener answers: it reads a `Syn`, runs `listen_start`, and if it accepts, logs the answer,
/// keeps its session and sends the `SynAck`.
#[allow(clippy::too_many_arguments)]
fn listen(
    world: &mut World,
    listener: u64,
    dialer: u64,
    namespace: u64,
    early: bool,
    now: u64,
    start: u64,
    end: u64,
    syn: usize,
) {
    if syn >= world.network.len() {
        return;
    }
    let msg = match &world.network[syn] {
        Message::Syn(msg) => copy_syn(msg),
        _ => return,
    };
    let signer = Signer(listener);
    let peer = model::identity(dialer);
    let fresh = draw(world);
    let context = Context {
        early,
        transcript: model::start(namespace, early),
        now,
        window: Window { start, end },
        signer: &signer,
        peer: &peer,
    };
    if let Ok((transcript, syn_ack)) = rules::listen_start(&Native, context, Draw(fresh), &msg) {
        world.events.push(Event::ListenAnswered {
            listener,
            dialer,
            transcript: transcript.clone(),
        });
        world.sessions.push(Session::Listener {
            listener,
            dialer,
            transcript,
        });
        send(world, Message::SynAck(syn_ack));
    }
}

/// Whether `finished` from position `i` on contains `session`.
fn taken(finished: &[usize], session: usize, i: usize) -> bool {
    if i >= finished.len() {
        return false;
    }
    if finished[i] == session {
        return true;
    }
    taken(finished, session, i + 1)
}

/// A dialer finishes: it reads a `SynAck`, takes its session and runs `dial_end`. If it accepts,
/// it logs the finish and sends the `Ack`.
fn finish_dial(world: &mut World, session: usize, syn_ack: usize) {
    if syn_ack >= world.network.len()
        || session >= world.sessions.len()
        || taken(&world.finished, session, 0)
    {
        return;
    }
    let msg = match &world.network[syn_ack] {
        Message::SynAck(msg) => copy_syn_ack(msg),
        _ => return,
    };
    let (dialer, listener, secret, transcript, start, end) = match &world.sessions[session] {
        Session::Dialer {
            dialer,
            listener,
            secret,
            transcript,
            start,
            end,
        } => (
            *dialer,
            *listener,
            *secret,
            transcript.clone(),
            *start,
            *end,
        ),
        Session::Listener { .. } => return,
    };
    world.finished.push(session);
    let peer = model::identity(listener);
    let window = Window { start, end };
    if let Ok((ack, transcript)) =
        rules::dial_end(&Native, secret, transcript, &peer, &window, &msg)
    {
        world.events.push(Event::DialFinished {
            dialer,
            listener,
            transcript,
        });
        send(world, Message::Ack(ack));
    }
}

/// A listener finishes: it reads an `Ack`, takes its session and runs `listen_end`. If it accepts,
/// it logs the finish.
fn finish_listen(world: &mut World, session: usize, ack: usize) {
    if ack >= world.network.len()
        || session >= world.sessions.len()
        || taken(&world.finished, session, 0)
    {
        return;
    }
    let confirmation = match &world.network[ack] {
        Message::Ack(confirmation) => confirmation.clone(),
        _ => return,
    };
    let (listener, dialer, transcript) = match &world.sessions[session] {
        Session::Listener {
            listener,
            dialer,
            transcript,
        } => (*listener, *dialer, transcript.clone()),
        Session::Dialer { .. } => return,
    };
    world.finished.push(session);
    if let Some(transcript) = rules::listen_end(&Native, transcript, &confirmation) {
        world.events.push(Event::ListenFinished {
            listener,
            dialer,
            transcript,
        });
    }
}

/// The attacker learns what a session keeps, if it still keeps anything.
fn compromise_session(world: &mut World, session: usize) {
    if session >= world.sessions.len() || taken(&world.finished, session, 0) {
        return;
    }
    let (owner, transcript, leak) = match &world.sessions[session] {
        Session::Dialer {
            dialer,
            secret,
            transcript,
            ..
        } => (*dialer, transcript.clone(), Term::Fresh(*secret)),
        Session::Listener {
            listener,
            transcript,
            ..
        } => (*listener, transcript.clone(), transcript.clone()),
    };
    world
        .events
        .push(Event::SessionCompromised { owner, transcript });
    world.known.push(leak);
}

/// Run one action.
fn step(world: &mut World, action: &Action) {
    match action {
        Action::Fresh => {
            let n = draw(world);
            world.known.push(Term::Fresh(n));
        }
        Action::CompromiseKey(p) => {
            world.events.push(Event::KeyCompromised(*p));
            world.known.push(Term::Key(*p));
        }
        Action::CompromiseSession(s) => compromise_session(world, *s),
        Action::SendSyn { time_ms, epk, sig } => {
            if let (Some(epk), Some(sig)) = (derive(&world.known, epk), derive(&world.known, sig))
            {
                send(
                    world,
                    Message::Syn(Syn {
                        time_ms: *time_ms,
                        epk,
                        sig,
                    }),
                );
            }
        }
        Action::SendSynAck {
            time_ms,
            epk,
            sig,
            confirmation,
        } => {
            if let (Some(epk), Some(sig), Some(confirmation)) = (
                derive(&world.known, epk),
                derive(&world.known, sig),
                derive(&world.known, confirmation),
            ) {
                send(
                    world,
                    Message::SynAck(SynAck {
                        time_ms: *time_ms,
                        epk,
                        sig,
                        confirmation,
                    }),
                );
            }
        }
        Action::SendAck(confirmation) => {
            if let Some(confirmation) = derive(&world.known, confirmation) {
                send(world, Message::Ack(confirmation));
            }
        }
        Action::Dial {
            dialer,
            listener,
            namespace,
            early,
            now,
            start,
            end,
        } => dial(
            world, *dialer, *listener, *namespace, *early, *now, *start, *end,
        ),
        Action::Listen {
            listener,
            dialer,
            namespace,
            early,
            now,
            start,
            end,
            syn,
        } => listen(
            world, *listener, *dialer, *namespace, *early, *now, *start, *end, *syn,
        ),
        Action::FinishDial { session, syn_ack } => finish_dial(world, *session, *syn_ack),
        Action::FinishListen { session, ack } => finish_listen(world, *session, *ack),
    }
}

/// Run `actions` in order from the empty state.
pub(crate) fn execute(actions: &[Action]) -> World {
    let mut world = World {
        known: Vec::new(),
        network: Vec::new(),
        events: Vec::new(),
        sessions: Vec::new(),
        finished: Vec::new(),
        fresh: 0,
    };
    let mut i = 0;
    while i < actions.len() {
        step(&mut world, &actions[i]);
        i += 1;
    }
    world
}
