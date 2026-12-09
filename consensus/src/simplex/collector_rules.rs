//! Decisions shared by the batcher's three certificate phases.

/// Whether the two disjoint vote counts reach the certificate threshold.
pub(super) const fn has_quorum(quorum: usize, verified: usize, additional: usize) -> bool {
    verified.saturating_add(additional) >= quorum
}

/// Whether to process an unfinished phase. Once its subject is known, a
/// non-batchable scheme verifies pending votes eagerly, and a batchable scheme
/// waits for a candidate quorum. An already verified quorum can assemble
/// without consulting the selected proposal or pending votes.
pub(super) fn ready_to_construct(
    quorum: usize,
    verified: usize,
    pending: usize,
    subject_known: bool,
    is_batchable: impl FnOnce() -> bool,
) -> bool {
    has_quorum(quorum, verified, 0)
        || (subject_known
            && pending != 0
            && (!is_batchable() || has_quorum(quorum, verified, pending)))
}

/// Whether an existing verified quorum can ignore pending votes.
pub(super) const fn skip_pending(quorum: usize, verified: usize) -> bool {
    has_quorum(quorum, verified, 0)
}

/// Assembles a verification-backed certificate or returns the original inputs
/// to be retained for the next attempt.
pub(super) fn assemble_verified_quorum<T, C>(
    quorum: usize,
    verified: usize,
    additional: usize,
    inputs: T,
    assemble: impl FnOnce(T) -> C,
) -> Result<C, T> {
    if has_quorum(quorum, verified, additional) {
        Ok(assemble(inputs))
    } else {
        Err(inputs)
    }
}
