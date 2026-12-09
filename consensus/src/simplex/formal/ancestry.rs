//! Finalized histories within one rotating epoch.

pub mod model;

use model::{Edge, Row, admits_skipped_tip, compare, scan};

/// **Finalized rotating chains agree by prefix.** (Safety.) Given two chains
/// through the earlier finalized tip, disagreement requires either conflicting
/// notarizations at a common view or finalization and nullification of that
/// tip. Committee receipts for the relevant signed statements cannot support
/// both. Agreement compares all payloads and parent views through the tip.
/// The right chain either includes that view or supplies its crossing edge.
/// A finalization's matching notarization comes from its honest issuance.
pub fn finalized_rotating_prefix(n: u32, before: &[Row], tip: &Row, right_edge: &Edge) -> bool {
    if tip.left.is_none() {
        return true;
    }
    let state = scan(n, before);
    if !state.admitted {
        return true;
    }
    if tip.right.is_none() {
        // Genesis occupies view zero. Every slot through the tip has an
        // addressable view in the supplied epoch.
        let Some(view) = (before.len() as u64).checked_add(1) else { return true };
        return !admits_skipped_tip(n, view, right_edge, tip);
    }
    let final_state = compare(n, state, tip);
    !final_state.admitted || final_state.equal_prefix
}

pub mod history;
pub mod causal;
