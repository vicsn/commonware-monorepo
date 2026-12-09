//! Structural predicates for proposal parent spans.

pub(super) const fn parent_precedes(parent: u64, child: u64) -> bool {
    parent < child
}

pub(super) const fn skips_view(parent: u64, child: u64, view: u64) -> bool {
    parent_precedes(parent, view) && parent_precedes(view, child)
}

/// Checks each required nullification, starting just after the named parent.
/// The caller advances to the next term after a covering certificate.
pub(super) fn first_uncovered(
    parent: u64,
    child: u64,
    mut covered_until_next: impl FnMut(u64) -> Option<u64>,
) -> Option<u64> {
    let mut cursor = parent.saturating_add(1);
    while skips_view(parent, child, cursor) {
        match covered_until_next(cursor) {
            Some(next) if next > cursor => cursor = next,
            _ => return Some(cursor),
        }
    }
    None
}

/// Selects the ordinary local leader's preferred parent.
pub(super) fn ordinary_parent<V, D>(candidate: (V, D), missing: Option<V>) -> Result<(V, D), V> {
    match missing {
        Some(view) => Err(view),
        None => Ok(candidate),
    }
}

/// Resolves the parent payload for a structurally admissible peer proposal.
pub(super) fn resolved_parent<V, D>(
    missing: Option<V>,
    payload: impl FnOnce() -> Option<D>,
) -> Result<Option<D>, V> {
    match missing {
        Some(view) => Err(view),
        None => Ok(payload()),
    }
}
