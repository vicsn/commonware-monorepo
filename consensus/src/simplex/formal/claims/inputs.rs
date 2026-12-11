//! Owned inputs for the executable claims.

use super::terms::Statement;
use crate::{
    formal::environment::{
        harness::Request,
        model::{
            ancestry::{Edge, Row},
            history::{Observation, Round},
            quorum::Member,
            replay::{Crash, Entry},
            stable_term::Candidate,
        },
    },
    signing::Signing,
};

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SignerDiscipline<T, L> {
    pub(crate) state: Signing<T, L>,
    pub request: Request,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct PermissiveSigning;

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FinalizeOtherNotarizedSubject {
    pub voted: u64,
    pub notarized: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct VoteSubjectsFollowRoundEvidence {
    pub voted: u64,
    pub notarized: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct WithholdFinalizeOnEquivocation {
    pub voted: u64,
    pub notarized: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct PublicationWaitsForSync {
    pub view: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SyncReleasesPublication {
    pub view: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct PruningPreservesAnchor {
    pub vote: u64,
    pub finalized: u64,
    pub retention: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SkippedVoteStaysRetired {
    pub vote: u64,
    pub floor: u64,
    pub finalized: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct DurableAnchorSurvivesFloor {
    pub anchor: u64,
    pub floor: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ReplayPreservesSigningReservations {
    pub(crate) signing: Signing<(), ()>,
    pub entry: Entry,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CrashPreservesVoteDiscipline {
    pub crash: Crash,
    pub first: Statement,
    pub candidate: Statement,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CertifiedQuorumExclusion {
    pub n: u32,
    pub members: Vec<Member>,
    pub left: Statement,
    pub right: Statement,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FinalizationHasMatchingNotarization {
    pub n: u32,
    pub members: Vec<Member>,
    pub subject: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FinalizedRotatingPrefix {
    pub n: u32,
    pub before: Vec<Row>,
    pub tip: Row,
    pub right_edge: Edge,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CausalRotatingPrefix {
    pub n: u32,
    pub rows: Vec<Round>,
    pub floor: u64,
    pub payload: u64,
    pub left: Observation,
    pub right: Observation,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct StableTermFinalizeHeals {
    pub term_start: u64,
    pub view: u64,
    pub highest_nullify: u64,
    pub before: u64,
    pub after: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct StableCoverExclusion {
    pub n: u32,
    pub term_start: u64,
    pub nullify: u64,
    pub end: u64,
    pub history: Vec<Candidate>,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct HandoffFinalityRequiresParent {
    pub previous: u64,
    pub parent: u64,
    pub local_early_leader: bool,
    pub voted_notarize: bool,
    pub n: u32,
    pub parent_receipt: Member,
    pub received_parent_view: u64,
    pub explicitly_certified_or_finalized: bool,
    pub attempt_at: u64,
    pub preferred_parent: Option<(u64, u64)>,
    pub child_payload: u64,
    pub captured_payload: u64,
    pub valid_payload_at_recording: Option<u64>,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct HandoffFinalityHasAnchoredSigner {
    pub n: u32,
    pub members: Vec<Member>,
    pub parent: u64,
    pub payload: u64,
}

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ConditionalCollectorProgress {
    pub quorum: usize,
    pub verified: usize,
    pub pending: usize,
    pub valid_pending: usize,
    pub subject_known: bool,
    pub batchable: bool,
    pub optimistic_success: bool,
}
