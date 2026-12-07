# SAKE handshake, proved in Lean

Production runs every step of the SAKE handshake through
[`cryptography/src/handshake/sake/rules.rs`](../../cryptography/src/handshake/sake/rules.rs):
`dial_start`, `listen_start`, `dial_end` and `listen_end` fix what each peer commits, signs and
checks, and in which order, over the traits `Terms`, `Identity`, `Peer` and `Fresh`.
[`protocol.rs`](../../cryptography/src/handshake/sake/protocol.rs) instantiates them with BLAKE3
transcripts, X25519, the identity signatures of its peers and a random number generator, and keeps
every public type and signature. This crate proves, in Lean, what the steps guarantee. It follows
[`verification/merkle`](../merkle/README.md): each claim is a Rust function that returns `true`,
Aeneas extracts it, and Lean proves it returns `true` on every input.

## What an auditor reads

Only Rust. Everything added to verify the handshake lives in one module beside the steps,
[`sake/formal.rs`](../../cryptography/src/handshake/sake/formal.rs), compiled only for tests, and
split by how much review each part needs:

- [`rules.rs`](../../cryptography/src/handshake/sake/rules.rs): the code under proof, which has no
  imports. This crate compiles it unchanged.
- [`formal/claims.rs`](../../cryptography/src/handshake/sake/formal/claims.rs): the claims, and in
  its `terms` module what they are stated in (which earlier event a claim asks for, what a
  transcript extends). An auditor reads all of it.
- [`formal/model/`](../../cryptography/src/handshake/sake/formal/model): the threat model, one
  file per role. These are the assumptions the claims rest on, so an auditor reads all of it:
  - [`terms.rs`](../../cryptography/src/handshake/sake/formal/model/terms.rs), the cryptographic
    assumptions. `Term`: a value is the term of how it was computed, and two values are equal only when they
    were computed the same way. A transcript is the chain of packets committed to it, a signature
    verifies only for the key and message it was made with, a confirmation is a code of a label
    under a transcript, and a Diffie-Hellman secret is the pair of the two fresh values, smaller
    first, so both peers compute the same term.
  - [`instance.rs`](../../cryptography/src/handshake/sake/formal/model/instance.rs), the honest
    peers' side: `Native`, the instance of production's traits on terms that the steps run on,
    the `Signer` of a participant, and `Unbound`, an insecure instance whose transcripts do not
    commit ephemeral keys.
  - [`attacker.rs`](../../cryptography/src/handshake/sake/formal/model/attacker.rs), the
    attacker. `Recipe` and `derive`: a Dolev-Yao attacker. It knows a list of terms, and `derive` computes a
    term from it by a recipe: it reads every known term and every public value, builds terms with
    every constructor whose inputs it knows, and opens signatures, which is the only way it takes a
    term apart. A table at the top of the file lists the rules. Nothing else of a run reaches it.
    `man_in_the_middle` is a concrete attack on `Unbound` (see below).
  - [`trace.rs`](../../cryptography/src/handshake/sake/formal/model/trace.rs), runs of the steps on
    `Native` against the attacker. The claims about runs are stated over what a run records, its `Trace`:
    - A run executes a list of actions, all chosen by the attacker: who dials or answers whom, in
      which namespace and version, every clock value and window, which message a step reads, which
      messages it builds and sends, and when an identity key or what a peer keeps leaks.
    - A run records what the attacker knows (every field of every message sent and every value
      that leaked, in order), the network, the events in order (a position is a time) and the
      sessions.
    - A peer's last step takes its session, as production's `dial_end` and `listen_end` take
      `DialState` and `ListenState` by value, so a session finishes at most once and a compromise
      after that finds nothing.
- [`formal/harness.rs`](../../cryptography/src/handshake/sake/formal/harness.rs): plumbing that
  packages single steps on `Native` (the signature a dialer or listener makes, whether a listener
  rejects a `Syn`) for the claims to compare. It adds no assumption.

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| P1. A step rejects a peer timestamp outside its window, for every implementation of the traits, so before it calls any; on the symbolic instance it does not reject a timestamp inside the window | `listen_rejects_outside_window`, `dial_rejects_outside_window`, `listen_accepts_inside_window`, `dial_accepts_inside_window` | Safety |
| P2. A listener draws its ephemeral secret only after the dialer's signature verifies: a `Syn` rejected for its timestamp or signature is rejected the same way when drawing panics | `listen_draws_after_verifying` | Safety |
| P3. Honest runs complete: when each timestamp is inside the other's window, the four steps accept and both peers return the same secret transcript, in V0 and V1 | `handshake_completes` | Safety and liveness |
| P4. A step accepts only signatures with the expected peer's key; a dialer rejects the listener's signature of a transcript that does not extend its own; a listener does not finish on its own confirmation | `dial_accepts_only_listener`, `listen_accepts_only_dialer`, `dial_rejects_other_transcript`, `listen_rejects_own_confirmation` | Safety |
| P5. A dialer's signature fixes the namespace, the version, its timestamp, both identities and its ephemeral key; a listener's fixes those and its own timestamp and key; no transcript is signed in both roles | `dialer_signature_binds`, `listener_signature_binds`, `roles_sign_different_transcripts` | Safety |
| P6. The claims about runs are not empty: the run in which a dialer dials, the listener answers and both finish ends with both finished with one transcript | `handshake_reachable` | Liveness (reachability witness) |
| P7. Dialer authentication: a dialer that finishes with a listener and a secret transcript finishes one that this listener answered earlier for this dialer with this transcript, unless the listener's identity key leaked earlier | `dialer_authentication` | Safety |
| P8. Listener authentication: a listener that finishes with a dialer finishes one that this dialer started earlier with this listener, unless the dialer's identity key leaked earlier; a replayed `Syn` satisfies it | `listener_authentication` | Safety |
| P9. Secrecy, with forward secrecy: no recipe computes the secret transcript of a finished dialer (listener) from what the attacker knows, unless the peer's identity key leaked before the finish or what one of the two peers kept for the handshake leaked; identity keys that leak after the finish do not reveal it | `dialer_secrecy`, `listener_secrecy` | Safety |
| P10. Key confirmation for the listener: a listener that finishes finishes one that its dialer finished earlier with the same transcript, unless before that the dialer's identity key or what one of the peers kept leaked; so replaying a `Syn` does not by itself get a listener to finish | `listener_key_confirmation` | Safety |
| P11. Injective agreement: no two finishes of dialers share a secret transcript, and no two finishes of listeners do, whatever leaked | `injective_agreement` | Safety |
| P12. Erasure: once both peers finished with one transcript, a compromise of anything afterwards does not reveal it | `erasure` | Safety |
| P13. Versions do not mix: a listener of the other version rejects an honest dialer's `Syn`, and a dialer rejects every answer of a listener of the other version | `listener_rejects_other_version`, `dialer_rejects_other_version` | Safety |
| An insecure SAKE admits a man in the middle: on `Unbound`, an instance whose transcripts do not commit ephemeral keys, an attacker between an honest dialer and listener gets both to finish with different secret transcripts and computes both, impersonating each peer to the other and reading what they protect | `unbound_keys_admit_man_in_the_middle` | Liveness (reachability witness of an attack on an insecure instance) |

Each row is labelled with the kind of property its claims state about production's behaviour. Every
Lean theorem says that the claim function returns `true`, so the claim function itself terminates;
the label ignores that. A *safety* claim says that something bad never happens: a wrong acceptance
or rejection, a leaked secret or a disagreement between peers. A *liveness* claim promises that
something good does happen: a run completes or a state is reachable. P3 is both: the steps must not
reject an honest peer (safety) and the run must finish with equal transcripts (liveness). P6 and the
man-in-the-middle claim are reachability witnesses, labelled liveness: each shows by an explicit run
that a state is reachable, so that the safety claims about runs are not vacuous (P6) and that they
depend on the steps committing the signed keys (man in the middle, on the deliberately insecure
instance). P1 states two directions, each safety: a step rejects an out-of-window timestamp, and does
not reject an in-window one for its timestamp.

The claims about runs hold for every list of actions, so for every attacker strategy. They
exclude lists of more than `usize::MAX / 3` actions, which cannot exist in memory: each action
teaches the attacker at most three terms, and the run's lists must stay representable.

[`lean/CommonwareSake.lean`](lean/CommonwareSake.lean) runs `#check_claims`, the generic command of
[`verification/lean`](../lean) (a Lake path dependency shared by every target), which fails unless every extracted function of
`formal::claims` has a theorem stating exactly that it returns `true`, using only `propext`,
`Classical.choice` and `Quot.sound`. The rest of the Lean is checked proof: `Run.lean` equates the
extracted runs with a fold over lists, `Steps.lean` states what each production step computes on
terms, and the run invariants live in `Invariant.lean` (every identity key the attacker knows
leaked, and every signature under one was made by its owner's honest step), `Secrecy.lean` and
`Confirmation.lean`. The trusted base is that of every target: Charon, Aeneas and its library, Lean, and `Check.lean`
and `Prelude.lean` of `verification/lean`.

## Why the keys are signed

`unbound_keys_admit_man_in_the_middle` is Dolev and Yao's lesson about a public-key protocol that
encrypts a message and its sender's name separately, so that an attacker recombines them: here
each ephemeral key travels beside the transcript its owner signs, not inside it.
`man_in_the_middle` in `model/attacker.rs` is the attack, using only what the attacker draws and
reads off the wire and the rules of `derive`:

1. It forwards the dialer's `Syn` with its own ephemeral key in place of the dialer's. The
   dialer's signature still verifies, since it does not cover the key, and the listener answers.
2. It forwards the listener's `SynAck` with a second key of its own in place of the listener's,
   and with a confirmation of the transcript the dialer will compute: the dialer's signed
   transcript, which a signature reveals, the listener's timestamp, and the secret of the
   dialer's public key with the attacker's second key.
3. It sends the listener a confirmation of the listener's transcript, computed the same way.

Both peers finish, each with a secret transcript the attacker computes, and the two differ, so
neither shares a key with the other. `unbound_keys_admit_man_in_the_middle` in
[`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) also runs the same
attack on the symbolic instance of the production steps, where the dialer rejects the forged
`SynAck`: the listener's signature covers both keys. P7 and P9 prove that no attack succeeds there.

## Production's public steps

The extraction covers `rules.rs`, not the glue in `protocol.rs`: the version's flag, the window
built from the accepted range, and the mapping of rejections to errors. The test
`production_and_model_agree` in
[`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) runs production's public
steps (BLAKE3, X25519 and Ed25519) beside the symbolic instance on 288 combinations of namespaces,
versions, expected peers and timestamps, and checks that both accept and reject the same messages
for the same reason. This is a test, not a proof. The other tests run every claim on small runs.

## What is not proved

| Gap | Why |
| --- | --- |
| The production instance: BLAKE3 transcripts and their framing, X25519, the identity signatures, zeroization. | The claims hold for the symbolic instance; its terms are the assumptions. |
| Non-contributory exchanges. | Symbolic Diffie-Hellman has no low-order points; `test_non_contributory_exchange_fails` covers the rejection in production. |
| Time. Timestamps are attacker-chosen numbers; the window appears only in P1, P3 and P6. | The clock is outside the steps. |
| `protocol.rs`, the codecs, the stream wrapper and the record protocol. | Outside `rules.rs`; the glue is tested, not proved. |

## Running it

`bash verification/sake/check.sh` runs the Rust tests of the module, extracts the crate again with
the pinned Charon and Aeneas (`verification/extract.sh sake`), fails if the committed extraction in
`lean/CommonwareSake/Gen` differs, and builds the Lean. `FAST=1` skips the Rust; arguments name Lean
targets to build. A new worktree can copy each target's `lean/.lake` from another to avoid building Mathlib and
Aeneas again.

### Coverage

`verification/coverage/run.sh` reports, in a section of its own after the storage report, which
public entrypoints of `commonware-cryptography` reach the production functions the SAKE claims
cover; `verification/coverage/run.sh cryptography/src/handshake/sake/` runs only that section.
The claims cover `rules.rs`'s `dial_start`, `listen_start`, `dial_end`, `listen_end` and
`Window::contains`. Production's four public steps in `protocol.rs` each reach them through one
function of glue, themselves, and the report lists the trait implementations they dispatch to
(BLAKE3, X25519, the signer and the random number generator) as the claims' assumptions: on
production those implementations are not the symbolic instance the run claims are proved for.
