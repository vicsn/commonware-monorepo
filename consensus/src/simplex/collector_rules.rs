//! Synchronous construction shared by the batcher's three certificate phases.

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

/// Discards unnecessary pending votes before scheduling the construction worker.
pub(super) fn prepare_pending<P>(
    quorum: usize,
    verified: usize,
    pending: P,
    clear: impl FnOnce(P) -> P,
) -> P {
    if has_quorum(quorum, verified, 0) {
        clear(pending)
    } else {
        pending
    }
}

/// The assembly result and any votes and attribution to return to the collector.
pub(super) enum Construction<C, V, N, I> {
    Optimistic(C),
    Verified {
        result: Result<C, (V, N)>,
        invalid: I,
        fallback: bool,
    },
}

/// Processes the buffers of a scheduled attempt. `process` dispatches to
/// optimistic assembly if its first argument is true and verifies pending votes
/// directly otherwise. Only optimistic assembly can return a certificate.
/// An unsuccessful optimistic attempt returns the same verification evidence
/// used by direct verification. `assemble` consumes the whole verified quorum.
///
/// `count_buffered` returns the verified and pending lengths in that order.
/// The caller uses [prepare_pending] before scheduling the worker.
pub(super) fn construct<P, V, N, C, I>(
    quorum: usize,
    pending: P,
    verified: V,
    count_buffered: impl FnOnce(&V, &P) -> (usize, usize),
    process: impl FnOnce(bool, P, &V) -> Result<C, (N, I)>,
    count: impl FnOnce(&N) -> usize,
    assemble: impl FnOnce(V, N) -> C,
) -> Construction<C, V, N, I> {
    let (verified_count, pending_count) = count_buffered(&verified, &pending);
    let optimistic = has_quorum(quorum, verified_count, pending_count);
    let (newly_verified, invalid) = match process(optimistic, pending, &verified) {
        Ok(certificate) => return Construction::Optimistic(certificate),
        Err(verification) => verification,
    };
    let result = if has_quorum(quorum, verified_count, count(&newly_verified)) {
        Ok(assemble(verified, newly_verified))
    } else {
        Err((verified, newly_verified))
    };
    Construction::Verified {
        result,
        invalid,
        fallback: optimistic,
    }
}
