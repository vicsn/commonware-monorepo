//! The terms the claims of `super` are stated in: prefixes and when two operations are the
//! same. Byte equality comes from the shared hash model, `crate::formal_hash`. Lean checks
//! every function of `super` as a claim, so these live in a module of their own.

use super::inputs::Operation;
use crate::{formal_hash::bytes_eq, qmdb::operation::frame::Keyless};

/// Whether a part with this encoding can be in memory. Longer parts cannot exist; excluding them
/// keeps the encoding's length representable.
const fn part_fits(part: &[u8]) -> bool {
    part.len() <= usize::MAX / 4
}

/// Whether `op` can be in memory: each of its parts can.
pub(crate) fn fits(op: &Operation) -> bool {
    match op {
        Keyless::Append(value) => part_fits(value),
        Keyless::Commit(None, floor) => part_fits(floor),
        Keyless::Commit(Some(metadata), floor) => part_fits(metadata) && part_fits(floor),
    }
}

/// Whether the parts of `op` have the sizes of the fixed encoding: `value_size` bytes for a
/// value, which can be in memory, and 8 for a floor.
pub(crate) const fn fixed_sizes(op: &Operation, value_size: usize) -> bool {
    if value_size > usize::MAX / 4 {
        return false;
    }
    match op {
        Keyless::Append(value) => value.len() == value_size,
        Keyless::Commit(None, floor) => floor.len() == 8,
        Keyless::Commit(Some(metadata), floor) => metadata.len() == value_size && floor.len() == 8,
    }
}

/// Whether `op` is a commit.
pub(crate) const fn is_commit(op: &Operation) -> bool {
    match op {
        Keyless::Append(_) => false,
        Keyless::Commit(_, _) => true,
    }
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

/// Whether `a` and `b` are the same operation: the same variant with the same parts.
pub(crate) fn same_operation(a: &Operation, b: &Operation) -> bool {
    match (a, b) {
        (Keyless::Append(a), Keyless::Append(b)) => bytes_eq(a, b),
        (Keyless::Commit(None, a), Keyless::Commit(None, b)) => bytes_eq(a, b),
        (Keyless::Commit(Some(ma), a), Keyless::Commit(Some(mb), b)) => {
            bytes_eq(ma, mb) && bytes_eq(a, b)
        }
        _ => false,
    }
}

/// Whether `a` and `b` are commits that carry metadata encodings of which one is a proper prefix
/// of the other, if the commits differ and have one encoding: a value codec that is not
/// prefix-free.
pub(crate) fn prefix_conflict(a: &Operation, b: &Operation) -> bool {
    match (a, b) {
        (Keyless::Commit(Some(a), _), Keyless::Commit(Some(b), _)) => {
            is_prefix(a, b) || is_prefix(b, a)
        }
        _ => false,
    }
}
