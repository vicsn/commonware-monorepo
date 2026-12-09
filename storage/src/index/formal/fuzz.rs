//! Runs the claims under a fuzzer, on production's `Cursor` and `Values`. Every chain is a chain
//! the index may hold, so the inputs need no shaping.

use super::claims::{self, inputs};

/// A claim about the chain of a translated key and the input it runs on.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[derive(Debug)]
pub enum Claim {
    /// The input of `chain_visits`.
    ChainVisits(inputs::Chain),
    /// The input of `update_replaces`.
    UpdateReplaces(inputs::UpdateReplaces),
    /// The input of `insert_appends`.
    InsertAppends(inputs::InsertAppends),
}

/// Whether `claim` holds on its input.
pub fn check(claim: &Claim) -> bool {
    match claim {
        Claim::ChainVisits(input) => claims::chain_visits(input),
        Claim::UpdateReplaces(input) => claims::update_replaces(input),
        Claim::InsertAppends(input) => claims::insert_appends(input),
    }
}
