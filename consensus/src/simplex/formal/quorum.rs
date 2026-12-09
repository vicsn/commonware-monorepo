//! Same-round certificate compatibility. See `quorum_model` for the
//! signer-discipline, certificate-provenance, and observation premises.

use super::{quorum_model::{Member, Query, counts}, statement::{Statement, incompatible}};
use crate::threshold::{max_faults_3f1, quorum_size};

/// **Certified quorum exclusion.** (Safety.) Two quorum certificates at the
/// same round cannot notarize distinct proposals, finalize distinct proposals,
/// or finalize and nullify. The properties let replicas disregard duplicate
/// same-kind certificates and prevent both kinds of view resolution.
pub fn certified_quorum_exclusion(
    n: u32,
    members: &[Member],
    left: Statement,
    right: Statement,
) -> bool {
    if n == 0 || members.len() != n as usize || !incompatible(left, right) {
        return true;
    }
    let Some((l, r, faulty)) = counts(members, Query::Exclusion(left, right)) else {
        return true;
    };
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f) as u64;
    faulty > f as u64 || l < q || r < q
}

/// **Matching notarization.** (Safety.) A finalization quorum includes an
/// honest signature whose original issuance used an admitted matching
/// notarization. Together with notarization uniqueness, this rules out a
/// notarization for a different proposal in the finalized round.
pub fn finalization_has_matching_notarization(n: u32, members: &[Member], subject: u64) -> bool {
    if n == 0 || members.len() != n as usize {
        return true;
    }
    let f = max_faults_3f1(n);
    let q = quorum_size(n, f);
    let Some((l, r, faulty)) = counts(members, Query::MatchingNotarization(subject, n, q)) else {
        return true;
    };
    let q = q as u64;
    faulty > f as u64 || l < q || r < q
}
