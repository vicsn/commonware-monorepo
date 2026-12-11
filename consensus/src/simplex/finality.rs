//! Finalize gates shared by the voter and its formal claims.

/// Locates the highest outstanding local timeout in the candidate's term.
/// The lookup returns the greatest local nullify vote in the half-open range.
pub(crate) fn blocking_nullify(
    term_start: u64,
    view: u64,
    finalized: u64,
    latest: impl FnOnce(u64, u64) -> Option<u64>,
) -> Option<u64> {
    match blocking_nullify_start(term_start, view, finalized) {
        Some(start) => latest(start, view),
        None => None,
    }
}

/// First view in the half-open timeout search range, if it is nonempty.
pub(crate) fn blocking_nullify_start(term_start: u64, view: u64, finalized: u64) -> Option<u64> {
    let after_finality = finalized.saturating_add(1);
    let start = if term_start > after_finality {
        term_start
    } else {
        after_finality
    };
    if start >= view {
        return None;
    }
    Some(start)
}

/// Finds the parent whose explicit ancestry is required for certification or finalization.
pub(crate) fn required_parent(
    in_term: Option<u64>,
    previous: Option<u64>,
    proposed_parent: u64,
    local_early_vote: impl FnOnce() -> bool,
) -> Option<u64> {
    if in_term.is_some() {
        return in_term;
    }
    match previous {
        Some(previous) if previous == proposed_parent && local_early_vote() => Some(previous),
        _ => None,
    }
}

/// Returns whether the required parent has explicit ancestry in the voter.
pub(crate) fn explicit_parent_ready(
    required: Option<u64>,
    explicit_ancestry: impl FnOnce(u64) -> bool,
) -> bool {
    match required {
        Some(parent) => explicit_ancestry(parent),
        None => true,
    }
}

/// Compares captured parent payload with the payload currently usable at its view.
pub(crate) fn matches_parent_payload<D: PartialEq>(captured: &D, usable: Option<&D>) -> bool {
    match usable {
        Some(usable) => D::eq(usable, captured),
        None => false,
    }
}
