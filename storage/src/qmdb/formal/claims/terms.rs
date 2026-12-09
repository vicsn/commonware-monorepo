//! The terms the claims of `super` are stated in: prefixes and when two operations are the
//! same. Byte equality comes from the shared hash model, `crate::formal_hash`. Lean checks
//! every function of `super` as a claim, so these live in a module of their own.

use crate::formal_hash::bytes_eq;

/// Whether an operation with these parts can be in memory. Longer parts cannot exist; excluding
/// them keeps the encoding's length representable.
pub(crate) const fn fits(value: &[u8], floor: &[u8]) -> bool {
    value.len() <= usize::MAX / 4 && floor.len() <= usize::MAX / 4
}

/// Whether `a` is a prefix of `b`.
pub(crate) const fn is_prefix(a: &[u8], b: &[u8]) -> bool {
    if a.len() > b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two operations, given as for `variable`, are the same: the same variant and the
/// same parts. The parts a variant does not carry are ignored.
#[allow(clippy::too_many_arguments)]
pub(crate) const fn same_operation(
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
) -> bool {
    if append_a || append_b {
        return append_a && append_b && bytes_eq(value_a, value_b);
    }
    present_a == present_b
        && (!present_a || bytes_eq(value_a, value_b))
        && bytes_eq(floor_a, floor_b)
}

/// Whether two commits carry metadata encodings of which one is a proper prefix of the other: a
/// value codec that is not prefix-free.
#[allow(clippy::too_many_arguments)]
pub(crate) const fn prefix_conflict(
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
) -> bool {
    !append_a
        && !append_b
        && present_a
        && present_b
        && (is_prefix(value_a, value_b) || is_prefix(value_b, value_a))
}
