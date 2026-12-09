//! Structural predicates for proposal parent spans.

use super::finality;

/// Checks a leader's captured parent against the preferred selection.
pub(super) fn matches_preferred<V: PartialEq, D: PartialEq>(
    captured: (V, &D),
    preferred: Option<(V, D)>,
) -> bool {
    match preferred {
        Some((view, payload)) => V::eq(&view, &captured.0) && D::eq(&payload, captured.1),
        None => false,
    }
}

/// Accepts a completed local build on the selected parent or still usable ancestry.
pub(super) fn captured_parent_valid<V: Copy + PartialEq, D: PartialEq>(
    captured: (V, &D),
    preferred: Option<(V, D)>,
    usable: impl FnOnce() -> Option<D>,
) -> bool {
    matches_preferred(captured, preferred)
        || finality::matches_parent_payload(captured.1, usable().as_ref())
}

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
