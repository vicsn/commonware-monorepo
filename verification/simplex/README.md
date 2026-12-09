# Simplex verification

The [Rust claims and extraction entry point](../../consensus/src/simplex/formal) describe the protocol evidence, environmental assumptions and properties. The extraction crate compiles the decision functions from their production source files. Charon and Aeneas translate the Rust claim bodies and their dependencies into [Lean](lean/CommonwareSimplex/Gen). The proof modules establish that each claim returns `ok true` for every input, including inputs outside the environmental assumptions, where conditional claims return true by implication.

Run `verification/simplex/check.sh` from the repository root. It runs the Rust tests, regenerates and compares the extraction, and builds the Lean library. Install the Lean version in [lean-toolchain](lean/lean-toolchain) and the Charon and Aeneas versions listed in [extract.sh](../extract.sh). An installation outside the hax cache can set `CHARON` and `AENEAS` to the respective executable paths.

The [claim checker](../lean/CommonwareVerification/Check.lean) compares each theorem's type against the extracted function and audits its axioms. Cryptographic authentication, journal storage and message delivery enter the claims through explicit evidence. The scope of each proof depends on which production decisions consume that evidence.


## Scope of the claims

| Claim module | Production decisions and scope |
| --- | --- |
| `signer` | Vote reservations for one signer and round, with the production slot selecting the candidate. Certificate-first replay can retain a different notarized subject from the signer's saved vote. A conflicting certificate in the live slot records equivocation. |
| `replay` | A projected pair of signing attempts separated by one crash, plus preservation of arbitrary existing signing locks by each compatible replay entry. A successful sync preserves its journal section until pruning. The configured finalized floor is authenticated in the same epoch. |
| `quorum` | Two issued candidate statements in either order, optionally separated by a crash. Committee indices identify distinct signers. A matching notarization must have quorum shares for its subject before admission and before the finalize attempt. Authentication, attribution to the original signing events, and injection of full proposals into subject IDs enter as premises. |
| `ancestry` | Two independently supplied rotating chains, enumerated from a common genesis through the earlier finalized tip. A node's signed parent is the preceding populated view on its chain. A disagreement needs conflicting same-view notarizations or a finalization and a crossing nullification. The voter-to-chain projection and completeness of the crossing edge are premises. |
| `stable_term` | Same-term certificate candidates can use earlier admitted frontiers for healing. A covering nullification prevents the first conflicting finalization. A pipelined term-start child's notarization and finalization need an honest common signer with explicit parent evidence. The term bounds, current-view timeout ordering, local role, application verdict and parent ancestry supplied by the driver are premises. |
| `collector` | A scheduled, uncancelled attempt in one incomplete phase, starting with one retained delivery slot per committee member. Subject filtering and duplicate admission precede this boundary. Sufficient valid votes yield optimistic or verification-backed assembly under the scheme's verification and assembly contracts. |

These properties quantify over the inputs to the shared synchronous decisions. The async actor's full event loop, the journal implementation, cryptographic primitives, network scheduling and application callbacks are outside the extracted crate.
