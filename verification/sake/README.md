# SAKE handshake, proved in Lean

Production runs every step of the SAKE handshake through
[`cryptography/src/handshake/sake/rules.rs`](../../cryptography/src/handshake/sake/rules.rs):
`dial_start`, `listen_start`, `dial_end` and `listen_end` fix what each peer commits, signs and
checks, and in which order, over the traits `Terms`, `Exchange`, `Confirm`, `Identity`, `Peer` and
`Fresh`.
[`protocol.rs`](../../cryptography/src/handshake/sake/protocol.rs) instantiates them with BLAKE3
transcripts, X25519, the identity signatures of its peers and a random number generator, and keeps
every public type and signature. The claims run the four steps of `rules.rs` against a Dolev-Yao
attacker. [`verification/README.md`](../README.md) describes the method.

## What an auditor reads

Everything added to verify the handshake lives in one module beside the steps,
[`sake/formal.rs`](../../cryptography/src/handshake/sake/formal.rs), compiled only for tests and
the fuzz target. The code under proof is
[`rules.rs`](../../cryptography/src/handshake/sake/rules.rs), which has no imports; this crate
compiles it unchanged. The files follow the layout of [`verification/README.md`](../README.md).

- [`formal/claims.rs`](../../cryptography/src/handshake/sake/formal/claims.rs): the claims. Each takes the hash, if it runs on one, and
  its input. An auditor reads all of it, with:
  - [`claims/inputs.rs`](../../cryptography/src/handshake/sake/formal/claims/inputs.rs), one struct per claim holding what it quantifies
    over besides the hash. Claims with the same inputs share one (`Handshake`, `AtTime`,
    `Secrecy`), and `ListenStep`, `DialerRun` and `ListenerRun` are parts that several share.
  - [`claims/terms.rs`](../../cryptography/src/handshake/sake/formal/claims/terms.rs), what the claims are stated in: which earlier event
    a claim asks for, what a transcript extends, what a signature was made with.
- [`formal/attacker.rs`](../../cryptography/src/handshake/sake/formal/attacker.rs): what the attacker controls, which bounds what the
  claims about runs quantify over, so an auditor reads all of it. `Recipe` and `derive`: a
  Dolev-Yao attacker. It knows a list of terms, and `derive` computes a term from it by a recipe:
  it reads every known term and every public value, builds terms with every constructor whose
  inputs it knows, and opens signatures, which is the only way it takes a term apart. It knows
  every point of small order and re-encodes any key it knows, within its class. A table at the top
  of the file lists the rules. `Action` and `Schedule`: a run executes a list of actions, all
  chosen by the attacker: who dials or answers whom, in which namespace and version, every clock
  value and window, every message a step reads, which it builds from what it knows (`SynRecipe`,
  `SynAckRecipe`), and when an identity key or what a peer keeps leaks. There is no network
  beside the attacker's knowledge: it knows every field of every message sent, so it can rebuild
  and replay any of them. The test-only `Unbound` and `man_in_the_middle` are
  an attack on a deliberately insecure instance (see
  [Why the keys are signed](#why-the-keys-are-signed)).
- [`formal/environment/`](../../cryptography/src/handshake/sake/formal/environment): what the claims run on.
  - [`model/`](../../cryptography/src/handshake/sake/formal/environment/model), the assumptions the claims rest on, so an auditor reads
    all of it:
    - [`symbolic.rs`](../../cryptography/src/handshake/sake/formal/environment/model/symbolic.rs), the cryptographic assumptions. `Term`:
      a value is the term of how it was computed, and two values are equal only when they were
      computed the same way. A transcript is the chain of packets committed to it, a signature
      verifies only for the key and message it was made with, a confirmation is a code of a label
      under a transcript, and a Diffie-Hellman secret is the pair of the two fresh values, smaller
      first, so both peers compute the same term. An ephemeral key is its bytes:
      `Ephemeral(n, raw)` is the key of fresh value `n` in encoding `raw`, and `LowOrder(raw)` a
      point of small order. `class` names the point that X25519, which ignores the top bit, reduces
      modulo the prime and clears the cofactor, reads a key as: every
      encoding of `n` is one class, and every point of small order another. `shared` reads its
      peer only through its class, and gives no secret for a point of small order, as production's
      exchange rejects it; a transcript commits the key's bytes.
    - [`instance.rs`](../../cryptography/src/handshake/sake/formal/environment/model/instance.rs), the honest peers' side: `Native`, the
      instance of production's traits on terms that the steps run on, and the `Signer` of a
      participant; and, with the hash opened, the confirmations `Hashed` and the peer identity
      `Keyed`, which compare transcripts and confirmations only by the bytes of their digests under any
      `Hash<Term>` of the shared hash model,
      [`cryptography/src/formal/environment.rs`](../../cryptography/src/formal/environment.rs). A
      signature verifies when the digest of what it signs has the bytes of the digest of the
      transcript it is checked against, and a confirmation is the digest of a code. The claims
      about single steps run on it, so they do not assume that the hash has no collisions.
    - [`trace.rs`](../../cryptography/src/handshake/sake/formal/environment/model/trace.rs), runs of the steps on `Native` against the
      attacker. The claims about runs are stated over what a run records, its `Trace`:
      - A run records what the attacker knows (every field of every message sent and every value
        that leaked, in order), the events in order (a position is a time) and the sessions.
      - A peer's last step takes its session, as production's `dial_end` and `listen_end` take
        `DialState` and `ListenState` by value, so a session finishes at most once and a
        compromise after that finds nothing.
  - [`harness.rs`](../../cryptography/src/handshake/sake/formal/environment/harness.rs), plumbing that packages single steps on the
    hashed instance (the signature a dialer or listener makes, whether a listener rejects a `Syn`,
    the transcript a step checks a signature against) for the claims to compare. It adds no
    assumption.
  - [`extract.rs`](../../cryptography/src/handshake/sake/formal/environment/extract.rs), the searches for the collisions the claims
    report. They need no review.
- [`formal/fuzz.rs`](../../cryptography/src/handshake/sake/formal/fuzz.rs): the glue that the `sake_formal` fuzz target drives, reviewed
  as a test. `Claim` has one variant per input struct and `check` runs its claims on a hash; the
  hashes are `Rendered` (no collisions), `Constant` (every two terms collide) and
  `Blake3Rendered` (production's BLAKE3). `honest` builds every claim's input from an honest
  handshake, and `run_production` and `run_symbolic` compare production's public steps with the
  hashed instance (see [Production's public steps](#productions-public-steps)).
- [`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs): the tests, which run every claim on small runs and on honest
  inputs, and compare production's public steps with the hashed instance.

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| A listener draws its ephemeral secret only after the dialer's signature verifies: a `Syn` rejected for its timestamp or signature is rejected the same way when drawing panics | `listen_draws_after_verifying` | Safety |
| Honest runs complete: when each timestamp is inside the other's window, the four steps accept and both peers return the same secret transcript, in V0 and V1, from any transcript that both start from | `handshake_completes` | Safety and liveness |
| A last step accepts only a message whose timestamp is inside its window and that is signed with the expected peer's key; a dialer accepts only the listener's signature of a transcript that extends its own, or that collides with the one it checked | `dial_accepts_only`, `listen_accepts_only` | Safety |
| A dialer's signature fixes the namespace, the version, its timestamp, both identities and its ephemeral key; a listener's fixes those and its own timestamp and key; no transcript is signed in both roles. Two signatures that a verifier cannot tell apart and that differ in any of these yield a collision | `dialer_signature_binds`, `listener_signature_binds`, `roles_sign_different_transcripts` | Safety |
| The claims about runs are not empty: the run in which a dialer dials, the listener answers and both finish ends with both finished with one transcript | `handshake_reachable` | Liveness (reachability witness) |
| Dialer authentication: a dialer that finishes with a listener and a secret transcript finishes one that this listener answered earlier for this dialer with this transcript, unless the listener's identity key leaked earlier | `dialer_authentication` | Safety |
| Listener authentication: a listener that finishes with a dialer finishes one that this dialer started earlier with this listener, unless the dialer's identity key leaked earlier; a replayed `Syn` satisfies it | `listener_authentication` | Safety |
| Secrecy, with forward secrecy: no recipe computes the secret transcript of a finished dialer (listener) from what the attacker knows, unless the peer's identity key leaked before the finish or what one of the two peers kept for the handshake leaked; identity keys that leak after the finish do not reveal it | `dialer_secrecy`, `listener_secrecy` | Safety |
| Key confirmation for the listener: a listener that finishes finishes one that its dialer finished earlier with the same transcript, unless before that the dialer's identity key or what one of the peers kept leaked; so replaying a `Syn` does not by itself get a listener to finish, and a listener does not finish on its own confirmation sent back | `listener_key_confirmation` | Safety |
| Injective agreement: no two finishes of dialers share a secret transcript, and no two finishes of listeners do, whatever leaked | `injective_agreement` | Safety |
| Erasure: once both peers finished with one transcript, a compromise of anything afterwards does not reveal it | `erasure` | Safety |
| Versions do not mix: a listener of the other version rejects an honest dialer's `Syn`, and a dialer rejects every answer of a listener of the other version, or the transcript signed and the one checked collide | `listener_rejects_other_version`, `dialer_rejects_other_version` | Safety |
| Keys are read by class but signed by bytes: a step that accepts a message has a key that is not of small order, and a listener rejects an honest dialer's `Syn` whose key was replaced by any other, even an equivalent one with other bytes, or the transcript signed and the one checked collide | `steps_reject_low_order`, `listener_rejects_reencoded_key` | Safety |

## Single steps, runs and the hash

The claims about single steps, every claim whose first argument is a `Hash`, hold for every
`Hash` whose functions return, as the Merkle claims hold for every `Nodes`: they assume nothing of
the hash, not even that it has no collisions. Where a hash with collisions could make a
step accept what the claim rules out, the claim instead exhibits a collision, two different terms
whose digests have the same bytes, and checks it with the shared hash model's `is_collision`. The
searches in `environment/extract.rs` that find the two terms need no review: a claim returns `true` on a collision
only if `is_collision` accepts it. `listen_draws_after_verifying` and `handshake_completes` need
no collision: a hash is a function, so equal transcripts have equal digests.

The claims about acceptance, signatures and versions (`listen_draws_after_verifying`,
`dial_accepts_only`, `listen_accepts_only`, `dialer_signature_binds`,
`listener_signature_binds`, `roles_sign_different_transcripts`,
`listener_rejects_other_version`, `dialer_rejects_other_version` and
`listener_rejects_reencoded_key`) also take the key exchange,
an `Exchange`, from their caller and hold for every one whose functions return: none of their
conclusions depends on the secret it computes, and the binding claims compare the ephemeral keys
that the steps send, not the secrets they drew. `handshake_completes`, `steps_reject_low_order`
and the claims about runs keep the symbolic exchange of `Native`: they are about agreement,
secrecy or keys of small order.

The claims about runs, `handshake_reachable` and every claim over a `Schedule` of `Action`s, are stated
on `Native`, whose terms are equal only when they were computed the same way: for them the hash is
still ideal. They hold for every list of actions, so for every attacker strategy. They exclude
lists of more than `usize::MAX / 3` actions, which cannot exist in memory: each action teaches the
attacker at most three terms, and the run's lists must stay representable.

In the Lean, `Run.lean` equates the extracted runs with a fold over lists, `Steps.lean` and
`Hashed.lean` state what each production step computes on the symbolic and the hashed instance,
`Kex.lean` what it computes under any key exchange,
and the run invariants live in `Invariant.lean` (every identity key the attacker knows leaked,
and every signature under one was made by its owner's honest step), `Secrecy.lean` and
`Confirmation.lean`.

## Why the keys are signed

The test `unbound_keys_admit_man_in_the_middle` in
[`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) is not a claim and is not
extracted: it is a concrete run on `Unbound`, a deliberately insecure instance of the traits whose
transcripts do not commit ephemeral keys, and says nothing about production. It shows Dolev and
Yao's lesson about a public-key protocol that encrypts a message and its sender's name separately,
so that an attacker recombines them: here each ephemeral key travels beside the transcript its
owner signs, not inside it. `man_in_the_middle` in
[`formal/attacker.rs`](../../cryptography/src/handshake/sake/formal/attacker.rs), compiled only for
tests, is the attack, using only what the
attacker draws and reads off the wire and the rules of `derive`:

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
both keys. `dialer_authentication` and `dialer_secrecy` prove that no attack succeeds there.

## Production's public steps

The extraction covers `rules.rs`, not the glue in `protocol.rs`: the version's flag, the window
built from the accepted range, and the mapping of rejections to errors. `run_production` and
`run_symbolic` in [`formal/fuzz.rs`](../../cryptography/src/handshake/sake/formal/fuzz.rs) run
production's public steps (BLAKE3, X25519 and Ed25519) and the hashed instance on one scenario.
The test `production_and_model_agree` runs them on every combination of a set of namespaces,
versions, expected peers and timestamps, and the `sake_formal` fuzz target on arbitrary scenarios,
and both check that the two accept and reject the same messages for the same reason. This is a
test, not a proof.

## What is not proved

| Gap | Why |
| --- | --- |
| The production instance: BLAKE3 transcripts and their framing, X25519, the identity signatures, zeroization. | The claims hold for the symbolic and hashed instances; their terms are the assumptions. The hashed instance assumes nothing of the hash, but its digests are of terms, not of BLAKE3's framing of their bytes. |
| Hash collisions in runs. | The claims about runs run on `Native`, whose transcripts are equal only when they were committed the same way. |
| X25519's classes as curve points. | The model names a class by a fresh value or by small order, not by a point. The test `x25519_reads_equivalent_keys_as_one_point` checks with x25519-dalek that a set top bit and an unreduced coordinate keep the secret and that the point 0 gives the all-zero one, and `production_and_model_reject_reencoded_key` that production and the model reject a re-encoded key alike. |
| Time. Timestamps are attacker-chosen numbers; the window appears only in `dial_accepts_only`, `listen_accepts_only`, `handshake_completes` and `handshake_reachable`. | The clock is outside the steps. |
| `protocol.rs`, the codecs, the stream wrapper and the record protocol. | Outside `rules.rs`; the glue is tested, not proved. |

## Running it

`bash verification/sake/check.sh` runs the Rust tests of the module and `cargo build`, then
`prove.sh sake`. `FAST=1` skips the Rust; arguments name Lean targets to build. The fuzz target runs the claims
on arbitrary and honest inputs and the comparison with production:
`cargo +nightly fuzz run sake_formal` in `cryptography/`. A new worktree
can copy each target's `lean/.lake` from another to avoid building Mathlib and Aeneas again.

### Coverage

`verification/coverage/run.sh` reports, in a section of its own after the storage report, which
public entrypoints of `commonware-cryptography` reach the production functions the SAKE claims
cover; `verification/coverage/run.sh cryptography/src/handshake/sake/` runs only that section.
The claims cover `rules.rs`'s `dial_start`, `listen_start`, `dial_end`, `listen_end` and
`Window::contains`. Production's four public steps in `protocol.rs` each reach them through one
function of glue, themselves, and the report lists the trait implementations they dispatch to
(BLAKE3, X25519, the signer and the random number generator) as the claims' assumptions: on
production those implementations are not the symbolic instance the run claims are proved for.
