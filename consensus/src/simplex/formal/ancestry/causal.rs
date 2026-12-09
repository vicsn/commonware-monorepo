//! Prefix agreement for ordinary rotating issuance histories.
use super::history;

/// Two quorum finalizations derived from the supplied issuance histories each
/// have an admitted path to the common floor and agree through the earlier
/// finalized tip. A path can lose its ancestry while the evaluator continues
/// to process candidate shares at subsequent views.
pub fn causal_rotating_prefix(n: u32, rows: &[history::Round], floor: u64, payload: u64) -> bool {
    match history::evaluate(n, rows, floor, payload) {
        Some(h) if h.left.sealed && h.right.sealed => h.left.linked && h.right.linked && h.equal,
        _ => true,
    }
}
