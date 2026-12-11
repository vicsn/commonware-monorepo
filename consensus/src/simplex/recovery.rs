//! Synchronous decisions for the voter journal and finalized view boundary.

/// Whether a view still needs vote protection from its round state.
pub(crate) const fn above_finalized(view: u64, finalized: u64) -> bool {
    view > finalized
}

/// The first journal section retained when the finalized frontier advances.
pub(crate) const fn retention_floor(finalized: u64, retention: u64) -> u64 {
    finalized.saturating_sub(retention)
}

/// Whether a replayed finalization can serve as the durable restart anchor.
pub(crate) const fn anchors_floor(finalized: u64, floor: u64) -> bool {
    finalized >= floor
}

/// Advances the finalized frontier when a newer finalization arrives.
pub(crate) const fn advance_finalized(current: u64, observed: u64) -> u64 {
    if above_finalized(observed, current) {
        observed
    } else {
        current
    }
}

/// Returns whether startup replays the entry and whether it anchors the floor.
pub(crate) const fn startup_entry(view: u64, floor: u64, finalization: bool) -> (bool, bool) {
    (
        above_finalized(view, floor),
        finalization && anchors_floor(view, floor),
    )
}

/// The section written by this iteration but awaiting a successful sync.
pub(crate) struct JournalWrites {
    section: Option<u64>,
}

impl JournalWrites {
    pub(crate) const fn new() -> Self {
        Self { section: None }
    }

    pub(crate) const fn section(&self) -> Option<u64> {
        self.section
    }

    pub(crate) const fn record_append(&mut self, view: u64) {
        match self.section {
            Some(section) => assert!(
                section == view,
                "one voter iteration must append to a single journal section"
            ),
            None => self.section = Some(view),
        }
    }

    pub(crate) const fn record_sync(&mut self) {
        self.section = None;
    }

    pub(crate) const fn can_publish(&self) -> bool {
        self.section.is_none()
    }
}
