//! Two independently supplied chains within one epoch with rotating leaders.
//! Rows enumerate views after their common genesis through the earlier finalized
//! tip, inclusive. Each present payload names a proposal whose signed parent view
//! is the previous present slot on that chain. Thus every sequence of valid
//! parent pointers has a representation; omitted views on an edge need nullification.
//! Proposal signatures bind both the payload and that parent view.
//!
//! Each disputed view carries committee-indexed receipts as in the quorum model.
//! At a view where full proposals differ, tags 0 and 1 identify the left and
//! right signed subjects respectively. Other views need no certificate checks
//! to characterize a conflict, so their evidence can be omitted. Cryptographic
//! attribution binds shares to the indicated epoch, view, subject and identity.

use super::quorum::{Member, certified_pair};
use crate::{formal::claims::terms::Statement, parent_span::skips_view};

#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Row {
    pub left: Option<u64>,
    pub right: Option<u64>,
    pub receipts: Vec<Member>,
}

/// Comparison state after a common number of view slots.
pub struct Comparison {
    pub equal_prefix: bool,
    pub same_parent: bool,
    pub admitted: bool,
}

pub fn compare(n: u32, state: Comparison, row: &Row) -> Comparison {
    match (row.left, row.right) {
        (None, None) => state,
        (Some(left), Some(right)) => {
            let same = state.same_parent && left == right;
            let admitted = state.admitted
                && (same
                    || certified_pair(
                        n,
                        &row.receipts,
                        Statement::Notarize(0),
                        Statement::Notarize(1),
                    ));
            Comparison {
                equal_prefix: state.equal_prefix && same,
                same_parent: true,
                admitted,
            }
        }
        _ => Comparison {
            equal_prefix: false,
            same_parent: false,
            admitted: state.admitted,
        },
    }
}

pub fn scan(n: u32, rows: &[Row]) -> Comparison {
    let mut state = Comparison {
        equal_prefix: true,
        same_parent: true,
        admitted: true,
    };
    let mut i = 0;
    while i < rows.len() {
        state = compare(n, state, &rows[i]);
        i += 1;
    }
    state
}

/// The right-hand suffix crossing the left tip when its view is omitted.
/// Its parent and child are the signed edge endpoints on that history.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Edge {
    pub parent: u64,
    pub child: u64,
}

pub fn admits_skipped_tip(n: u32, tip: u64, edge: &Edge, row: &Row) -> bool {
    skips_view(edge.parent, edge.child, tip)
        && certified_pair(n, &row.receipts, Statement::Finalize(0), Statement::Nullify)
}
