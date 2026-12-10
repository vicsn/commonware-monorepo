//! Runs the claims under a fuzzer, on production's `excludes` and `next_index`.

use super::claims::{self, inputs};

/// A claim about exclusion proofs and the input it runs on.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[derive(Debug)]
pub enum Claim {
    /// The input of `exclusion_sound`.
    ExclusionSound(inputs::ExclusionSound),
    /// The input of `exclusion_complete`.
    ExclusionComplete(inputs::ExclusionComplete),
}

/// Whether `claim` holds on its input and on the input with its database replaced by the linked
/// database `linked` builds from the same keys.
pub fn check(claim: &Claim) -> bool {
    match claim {
        Claim::ExclusionSound(input) => {
            claims::exclusion_sound(input)
                && claims::exclusion_sound(&inputs::ExclusionSound {
                    state: linked(&input.state),
                    i: input.i,
                    query: input.query,
                })
        }
        Claim::ExclusionComplete(input) => {
            claims::exclusion_complete(input)
                && claims::exclusion_complete(&inputs::ExclusionComplete {
                    state: linked(&input.state),
                    query: input.query,
                })
        }
    }
}

/// The database an honest ordered database holds for the keys of `state`: its distinct keys in
/// ascending order, each carrying the next key, the last carrying the first.
pub fn linked(state: &inputs::Ordered) -> inputs::Ordered {
    let mut keys = state.keys.clone();
    keys.sort_unstable();
    keys.dedup();
    let nexts = (0..keys.len())
        .map(|i| keys[(i + 1) % keys.len()])
        .collect();
    inputs::Ordered { keys, nexts }
}
