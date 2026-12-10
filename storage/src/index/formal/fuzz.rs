//! Runs the claims under a fuzzer, on production's `Cursor` and `Values`. Every chain is a chain
//! the index may hold, so the inputs need no shaping.

use super::{
    super::chain::Tally,
    claims::{self, inputs},
};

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

/// Metrics that count nothing.
#[derive(Clone, Copy)]
struct Uncounted;

impl Tally for Uncounted {
    fn item_added(&self) {}

    fn item_removed(&self) {}

    fn key_removed(&self) {}
}

/// Whether `claim` holds on its input.
pub fn check(claim: &Claim) -> bool {
    match claim {
        Claim::ChainVisits(input) => claims::chain_visits(&Uncounted, input),
        Claim::UpdateReplaces(input) => claims::update_replaces(&Uncounted, input),
        Claim::InsertAppends(input) => claims::insert_appends(&Uncounted, input),
    }
}
