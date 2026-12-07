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
    first, so both peers compute the same term. An ephemeral key is its bytes: `Ephemeral(n, raw)`
    is the key of fresh value `n` in encoding `raw`, and `LowOrder(raw)` a point of small
    order. `equivalent` is the relation under which X25519, which ignores the top bit, reduces
    modulo the prime and clears the cofactor, reads two keys as one point: every encoding of `n`
    is one class, and every point of small order another. `shared` reads its peer only through
    its class, and gives no secret for a point of small order, as production's exchange rejects
    it; a transcript commits the key's bytes.
  - [`instance.rs`](../../cryptography/src/handshake/sake/formal/model/instance.rs), the honest
    peers' side: `Native`, the instance of production's traits on terms that the steps run on,
    and the `Signer` of a participant.
  - [`hashed.rs`](../../cryptography/src/handshake/sake/formal/model/hashed.rs), the same
    instance with the hash opened: `Hash` is any function from a term to a digest, and
    `Hashed` and `Keyed` compare transcripts and confirmations only by the bytes of their
    digests under it. A signature verifies when the digest of what it signs has the bytes of the
    digest of the transcript it is checked against, and a confirmation is the digest of a code.
    The claims about single steps run on it, so they do not assume that the hash has no
    collisions.
  - [`attacker.rs`](../../cryptography/src/handshake/sake/formal/model/attacker.rs), the
    attacker. `Recipe` and `derive`: a Dolev-Yao attacker. It knows a list of terms, and `derive` computes a
    term from it by a recipe: it reads every known term and every public value, builds terms with
    every constructor whose inputs it knows, and opens signatures, which is the only way it takes a
    term apart. It knows every point of small order and re-encodes any key it knows, within its
    class. A table at the top of the file lists the rules. Nothing else of a run reaches it.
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
| P2. A listener draws its ephemeral secret only after the dialer's signature verifies: a `Syn` rejected for its timestamp or signature is rejected the same way when drawing panics | `listen_draws_after_verifying` | Safety |
| P3. Honest runs complete: when each timestamp is inside the other's window, the four steps accept and both peers return the same secret transcript, in V0 and V1 | `handshake_completes` | Safety and liveness |
| P1, P4. A last step accepts only a message whose timestamp is inside its window and that is signed with the expected peer's key; a dialer accepts only the listener's signature of a transcript that extends its own, or that collides with the one it checked | `dial_accepts_only`, `listen_accepts_only` | Safety |
| P5. A dialer's signature fixes the namespace, the version, its timestamp, both identities and its ephemeral key; a listener's fixes those and its own timestamp and key; no transcript is signed in both roles. Two signatures that a verifier cannot tell apart and that differ in any of these yield a collision | `dialer_signature_binds`, `listener_signature_binds`, `roles_sign_different_transcripts` | Safety |
| P6. The claims about runs are not empty: the run in which a dialer dials, the listener answers and both finish ends with both finished with one transcript | `handshake_reachable` | Liveness (reachability witness) |
| P7. Dialer authentication: a dialer that finishes with a listener and a secret transcript finishes one that this listener answered earlier for this dialer with this transcript, unless the listener's identity key leaked earlier | `dialer_authentication` | Safety |
| P8. Listener authentication: a listener that finishes with a dialer finishes one that this dialer started earlier with this listener, unless the dialer's identity key leaked earlier; a replayed `Syn` satisfies it | `listener_authentication` | Safety |
| P9. Secrecy, with forward secrecy: no recipe computes the secret transcript of a finished dialer (listener) from what the attacker knows, unless the peer's identity key leaked before the finish or what one of the two peers kept for the handshake leaked; identity keys that leak after the finish do not reveal it | `dialer_secrecy`, `listener_secrecy` | Safety |
| P10. Key confirmation for the listener: a listener that finishes finishes one that its dialer finished earlier with the same transcript, unless before that the dialer's identity key or what one of the peers kept leaked; so replaying a `Syn` does not by itself get a listener to finish, and a listener does not finish on its own confirmation sent back | `listener_key_confirmation` | Safety |
| P11. Injective agreement: no two finishes of dialers share a secret transcript, and no two finishes of listeners do, whatever leaked | `injective_agreement` | Safety |
| P12. Erasure: once both peers finished with one transcript, a compromise of anything afterwards does not reveal it | `erasure` | Safety |
| P13. Versions do not mix: a listener of the other version rejects an honest dialer's `Syn`, and a dialer rejects every answer of a listener of the other version, or the transcript signed and the one checked collide | `listener_rejects_other_version`, `dialer_rejects_other_version` | Safety |
| P14. Keys are read by class but signed by bytes: a step that accepts a message has a key that is not of small order, and a listener rejects an honest dialer's `Syn` whose key was replaced by an equivalent one with other bytes, or the transcript signed and the one checked collide | `steps_reject_low_order`, `listener_rejects_reencoded_key` | Safety |

Each row is labelled with the kind of property its claims state about production's behaviour. Every
Lean theorem says that the claim function returns `true`, so the claim function itself terminates;
the label ignores that. A *safety* claim says that something bad never happens: a wrong acceptance
or rejection, a leaked secret or a disagreement between peers. A *liveness* claim promises that
something good does happen: a run completes or a state is reachable. P3 is both: the steps must not
reject an honest peer (safety) and the run must finish with equal transcripts (liveness). P6 is a
reachability witness, labelled liveness: it shows by an explicit run that a state is reachable, so
that the safety claims about runs are not vacuous.

The claims about single steps (P1 to P5, P13 and P14) hold for every `Hash` whose functions return,
as the Merkle claims hold for every `Nodes`: they assume nothing of the hash, not even that it has
no collisions. Where a hash with collisions could make a step accept what the claim rules out, the
claim instead exhibits a collision, two different terms whose digests have the same bytes, and
checks it with `is_collision` in `claims.rs`. The searches in `harness.rs` that find the two
terms need no review: a claim returns `true` on a collision only if `is_collision` accepts it.
P2 and P3 need no collision: a hash is a function, so equal transcripts have equal digests. The
claims about runs (P6 to P12) are stated on `Native`, whose terms are equal only when they were
computed the same way: for them the hash is still ideal.

The claims about runs hold for every list of actions, so for every attacker strategy. They
exclude lists of more than `usize::MAX / 3` actions, which cannot exist in memory: each action
teaches the attacker at most three terms, and the run's lists must stay representable.

[`lean/CommonwareSake.lean`](lean/CommonwareSake.lean) runs `#check_claims`, the generic command of
[`verification/lean`](../lean) (a Lake path dependency shared by every target), which fails unless every extracted function of
`formal::claims` has a theorem stating exactly that it returns `true`, using only `propext`,
`Classical.choice` and `Quot.sound`. The rest of the Lean is checked proof: `Run.lean` equates the
extracted runs with a fold over lists, `Steps.lean` and `Hashed.lean` state what each production
step computes on the symbolic and the hashed instance, and the run invariants live in `Invariant.lean` (every identity key the attacker knows
leaked, and every signature under one was made by its owner's honest step), `Secrecy.lean` and
`Confirmation.lean`. The trusted base is that of every target: Charon, Aeneas and its library, Lean, and `Check.lean`
and `Prelude.lean` of `verification/lean`.

## Why the keys are signed

The test `unbound_keys_admit_man_in_the_middle` in
[`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) is not a claim and is not
extracted: it is a concrete run on `Unbound`, a deliberately insecure instance of the traits whose
transcripts do not commit ephemeral keys, and says nothing about production. It shows Dolev and Yao's lesson about a public-key protocol that
encrypts a message and its sender's name separately, so that an attacker recombines them: here
each ephemeral key travels beside the transcript its owner signs, not inside it.
`man_in_the_middle` in that file is the attack, using only what the attacker draws and
reads off the wire and the rules of `derive`:

1. It forwards the dialer's `Syn` with its own ephemeral key in place of the dialer's. The
   dialer's signature still verifies, since it does not cover the key, and the listener answers.
2. It forwards the listener's `SynAck` with a second key of its own in place of the listener's,
   and with a confirmation of the transcript the dialer will compute: the dialer's signed
   transcript, which a signature reveals, the listener's timestamp, and the secret of the
   dialer's public key with the attacker's second key.
3. It sends the listener a confirmation of the listener's transcript, computed the same way.

Both peers finish, each with a secret transcript the attacker computes, and the two differ, so
neither shares a key with the other. The test also runs the same attack on the symbolic instance of
the production steps, where the dialer rejects the forged `SynAck`: the listener's signature covers
both keys. P7 and P9 prove that no attack succeeds there.

## Production's public steps

The extraction covers `rules.rs`, not the glue in `protocol.rs`: the version's flag, the window
built from the accepted range, and the mapping of rejections to errors. The test
`production_and_model_agree` in
[`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) runs production's public
steps (BLAKE3, X25519 and Ed25519) beside the hashed instance on 288 combinations of namespaces,
versions, expected peers and timestamps, and checks that both accept and reject the same messages
for the same reason. This is a test, not a proof. The other tests run every claim on small runs.

## What is not proved

| Gap | Why |
| --- | --- |
| The production instance: BLAKE3 transcripts and their framing, X25519, the identity signatures, zeroization. | The claims hold for the symbolic and hashed instances; their terms are the assumptions. The hashed instance assumes nothing of the hash, but its digests are of terms, not of BLAKE3's framing of their bytes. |
| Hash collisions in runs. | P6 to P12 run on `Native`, whose transcripts are equal only when they were committed the same way. |
| X25519's classes as curve points. | The model names a class by a fresh value or by small order, not by a point. The test `x25519_reads_equivalent_keys_as_one_point` checks with x25519-dalek that a set top bit and an unreduced coordinate keep the secret and that the point 0 gives the all-zero one, and `production_and_model_reject_reencoded_key` that production and the model reject a re-encoded key alike. |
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
