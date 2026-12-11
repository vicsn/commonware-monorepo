# Simplex voting and certificate rules, proved in Lean

The claims run the voter's [signing reservations](../../consensus/src/simplex/actors/voter/signing.rs)
and [proposal slot](../../consensus/src/simplex/actors/voter/slot_core.rs), the journal's
[publication and recovery decisions](../../consensus/src/simplex/recovery.rs), the
[parent-span](../../consensus/src/simplex/parent_span.rs) and
[finality](../../consensus/src/simplex/finality.rs) rules, and the batcher's
[synchronous construction worker](../../consensus/src/simplex/collector_rules.rs).
The [Lean entry point](lean/CommonwareSimplex.lean) checks the extracted claims and their
proof dependencies.

## What an auditor reads

| File | Review |
| --- | --- |
| [`claims.rs`](../../consensus/src/simplex/formal/claims.rs) | Every claim and its conditions. |
| [`claims/inputs.rs`](../../consensus/src/simplex/formal/claims/inputs.rs) | Every quantified input, including the finite evidence supplied for each certificate or history. |
| [`claims/terms.rs`](../../consensus/src/simplex/formal/claims/terms.rs) | The statement IDs and which votes conflict. |
| [`environment.rs`](../../consensus/src/simplex/formal/environment.rs) | Module declarations. |
| [`environment/model.rs`](../../consensus/src/simplex/formal/environment/model.rs) and [`model/`](../../consensus/src/simplex/formal/environment/model) | How the claims represent journal replay, admitted votes, certificate receipts, ancestry, term boundaries, and delivery. |
| [`environment/harness.rs`](../../consensus/src/simplex/formal/environment/harness.rs) | Focused production selector adapters for proposal evidence and the same-term timeout lookup. |
| [`fuzz.rs`](../../consensus/src/simplex/formal/fuzz.rs) and [`tests.rs`](../../consensus/src/simplex/formal/tests.rs) | Arbitrary claim dispatch and native exercises of the production decisions. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| Live and replayed votes select the proposal bound by their evidence. | `vote_subjects_follow_round_evidence` | Safety and liveness |
| Incompatible round-local reservations are excluded. | `signer_discipline`, `withhold_finalize_on_equivocation` | Safety |
| Compatible vote orders and certificate-first replay permit finalization. | `permissive_signing`, `finalize_other_notarized_subject` | Liveness |
| Publication waits for journal sync. | `publication_waits_for_sync` | Safety |
| Sync releases the publication guard. | `sync_releases_publication` | Liveness |
| Pruning and startup preserve the recovered frontier and signing discipline. | `pruning_preserves_anchor`, `skipped_vote_stays_retired`, `durable_anchor_survives_floor`, `replay_preserves_signing_reservations`, `crash_preserves_vote_discipline` | Safety |
| Incompatible certificates are excluded and finalization has a matching notarization. | `certified_quorum_exclusion`, `finalization_has_matching_notarization` | Safety |
| Finalized paths within the rotating epoch agree through their earlier tip, and independently observed output logs agree by prefix. | `finalized_rotating_prefix`, `causal_rotating_prefix` | Safety |
| A same-term nullify blocks finalization until a covering finalization heals it. | `stable_term_finalize_heals` | Safety and liveness |
| Stable-term finalization excludes a covering nullification, and handoff requires explicit parent evidence. | `stable_cover_exclusion`, `handoff_finality_requires_parent`, `handoff_finality_has_anchored_signer` | Safety |
| A scheduled collector with enough valid votes issues a certificate under the assembly contract. | `conditional_collector_progress` | Liveness |

## Evidence supplied to the claims

The committee models assign each index to one signer in the same epoch and committee. Share
authentication binds a signer, round, and full statement. A proposal ID binds its parent view
and payload. The exclusion and crash models grant the evidence needed to reach each signing
attempt, then compare the actual proposal selected by the production slot with the advertised
share subject. In the crash model the issued vote is the replay input, and the claim compares both actual issued
statements. Only the signing locks carry over to the later attempt, whose slot evidence is projected again. A nullify has no proposal
subject and the inputs fix its round. Byzantine participants can supply shares independently of
these transitions.

The matching-notarization model supplies the certified proposal independently of the finalization
subject. It checks that the notarization has enough shares before admission and the finalize
attempt. It then drives the production finalize selector, with an optional local notarize replayed
after the certificate, and tests the selected subject against the advertised share. The standalone
subject claim drives a live and a recovered slot with independently supplied proposal and
notarization IDs, including differing IDs. The shared matching witness can also take explicitly
attributed finalize shares and report an honest finalizer and a timely honest notarizer from
that finalizer’s own receipt. It binds both shares to the requested subject and reports their
issuance times and the finalizer’s admission time.

The replay projection assumes that a successful sync is durable, unpruned synced entries replay,
and an I/O error is fatal. The startup floor authenticates a finalization in the same epoch and
applies before replay. The durable frontier claim uses the actor's startup entry check and the
state's monotone frontier update. The publication proof uses the actor's append, stage, and sync
ordering.
Signing discipline ranges over both generic deadline types and every starting signing state.
That claim consumes its input by value so the reservation runs on the full supplied state.

The rotating-history claims start at a common floor. `finalized_rotating_prefix` takes two
proposed paths and a crossing edge. `causal_rotating_prefix` takes two finite ordinary
issuance histories, receives their authenticated share origins and local causal times, and
grants positive application verdicts. Each admitted prefix supplies the certified parent and
the nullification receipts for the intervening views. The model runs the voter's ordinary
parent selection and skip walk. Local builds use the same captured-parent acceptance as
`State::proposed`. The peer path resolves the requested parent and checks its bound payload
as `State::verification_matches` does. Both paths drive the actual proposal slot through the
corresponding build or verification transition and its notarize selector. The evaluator can
record a quorum finalization after an observer loses an admitted path. An independently supplied
nonempty output log at either observation must be an ordered prefix of that observer's lineage
through its first modeled finalization, with the sealing receipt already received. Skipped views
contribute no entry. The proof compares each supplied view, parent, and payload at common log
positions. The same fold can observe
the paired payloads supplied at one delivery row before that row advances the history.

For stable-term exclusion, quorum receipts determine the maximal earlier healing frontier.
The candidate timeout is reserved or restored in the production signing state; the voter's
same-term lookup range excludes covered local votes. The model projects the timeout index
onto the candidate vote. Ignoring other timeouts and granting all signers the latest
admitted frontier can only make finalization easier. Term bounds and the current-view
timeout before any later-view attempt are supplied.

For handoff the parent receipt binds the captured payload and precedes the local action.
A peer checks that binding on explicit ancestry. An early local leader can issue its
notarize without that ancestry. Its live vote or matching journal replay sets the local
notarize reservation, and the same required-parent selection and view-keyed ancestry
lookup used by `State::construct_finalize` govern its finalize attempt. That gate checks
ancestry at the required view. The authenticated receipt in the model binds that view to
the captured payload.

The collector claim starts at a scheduled, uncancelled attempt in an incomplete phase with one
retained delivery slot per committee member. The evidence gives disjoint counts for verified
and pending votes, and a count of valid votes within the pending set. The signature scheme returns
the valid pending
votes on fallback and assembles a quorum of verified votes. Without a known subject, the claim
requires a preverified quorum. The model supplies the scheme callbacks to the same construction
worker that processes live notarizes, nullifies, and finalizes. The claim checks for a certificate
in the worker's result.

## What is not proved

| Gap | Why |
| --- | --- |
| End-to-end voter and batcher actors, including scheduling, timeout delivery, and cancellation. | Claims drive the actors' shared synchronous decisions with finite evidence. |
| Full actor recovery and the journal implementation. | Replay and crash inputs supply authentic journal entries, pruning and sync evidence, and the authenticated startup floor. The signed artifact dispatch, replay ordering, and persistence depend on the actor and journal. |
| Full `State` eligibility and voting histories. | The round-local proofs run the selectors called by `Round::construct_notarize`, `Round::construct_finalize`, and local notarize replay. The history claims run shared parent binding and finality decisions over modeled reads. Certification, application verdicts, the per-view map and timeout index contents, view eligibility, replay correspondence, and actor scheduling remain inputs or correspondence obligations. |
| Cryptographic authentication, codecs, networking, and application callbacks. | The claims consume their indicated verdicts, share attribution, proposal IDs, and delivery history. |
| Stable-term or handoff composition with the causal rotating-history theorem. | The causal model covers ordinary issuance within a single rotating epoch. |
| Batcher admission, deduplication, and real signature scheme verification and assembly. | Retained votes and scheme outcomes are inputs to the collector model. |

## Running it

Run `verification/simplex/check.sh` from the repository root. It enables `arbitrary` for the
native claim checks, then compares a fresh extraction with `Gen/` and builds Lean. The check uses
the [Lean toolchain](lean/lean-toolchain) and the Charon and Aeneas versions pinned in
[extract.sh](../extract.sh).
