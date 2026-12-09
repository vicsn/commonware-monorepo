//! Structural predicates for proposal parent spans.

pub(super) const fn parent_precedes(parent: u64, child: u64) -> bool {
    parent < child
}

pub(super) const fn skips_view(parent: u64, child: u64, view: u64) -> bool {
    parent_precedes(parent, view) && parent_precedes(view, child)
}
