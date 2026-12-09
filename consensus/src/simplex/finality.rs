//! Finalize gates shared by the voter and its formal claims.

/// Returns the highest earlier same-term nullify vote if finality has yet to cover it.
pub(crate) const fn unhealed_nullify(highest: Option<u64>, finalized: u64) -> Option<u64> {
    match highest {
        Some(view) if view > finalized => Some(view),
        _ => None,
    }
}

/// Selects the predecessor that a locally led term-start proposal must certify.
pub(crate) const fn handoff_parent(
    previous: u64,
    parent: u64,
    local_early_leader: bool,
    voted_notarize: bool,
) -> Option<u64> {
    if previous == parent && local_early_leader && voted_notarize {
        Some(previous)
    } else {
        None
    }
}

/// Returns whether the required parent has explicit ancestry.
pub(crate) const fn explicit_parent_ready(requires_parent: bool, explicit_ancestry: bool) -> bool {
    !requires_parent || explicit_ancestry
}

/// Compares captured parent payload with the payload currently usable at its view.
pub(crate) fn matches_parent_payload<D: PartialEq>(captured: &D, usable: Option<&D>) -> bool {
    match usable {
        Some(usable) => D::eq(usable, captured),
        None => false,
    }
}
