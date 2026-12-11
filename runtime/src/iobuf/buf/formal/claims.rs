//! The claims. Each one is `fn claim(input: &inputs::Claim) -> bool` and holds when it returns
//! `true`. A claim that quantifies over a premise returns `true` when the premise fails.

use super::super::resolve_range;

#[path = "claims/inputs.rs"]
pub(super) mod inputs;

/// A range `start..end` inside `len` resolves to its own bounds.
pub fn resolve_range_exact(input: &inputs::Bounds) -> bool {
    if !(input.start <= input.end && input.end <= input.len) {
        return true;
    }
    resolve_range(input.len, input.start..input.end) == (input.start, input.end)
}

/// A range `start..` resolves to `(start, len)`.
pub fn resolve_range_from(input: &inputs::Bounds) -> bool {
    if input.start > input.len {
        return true;
    }
    resolve_range(input.len, input.start..) == (input.start, input.len)
}

/// `..` resolves to the whole buffer.
pub fn resolve_range_full(input: &inputs::Len) -> bool {
    resolve_range(input.len, ..) == (0, input.len)
}
