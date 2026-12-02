//! The claims about the encoding of keyless operations. Every function here returns `true` on
//! every input; Lean proves it for each function of this module, and fails if one is missing.

use super::{bytes_eq, fits, fixed, is_prefix, same_operation, variable};
use crate::qmdb::operation::frame::{APPEND, COMMIT, DELETE, SET, UPDATE};

/// **Tags.** The five operation tags differ, so the first byte of an encoded operation names its
/// variant, in every database.
pub(crate) const fn tags_differ() -> bool {
    COMMIT != UPDATE
        && COMMIT != DELETE
        && COMMIT != SET
        && COMMIT != APPEND
        && UPDATE != DELETE
        && UPDATE != SET
        && UPDATE != APPEND
        && DELETE != SET
        && DELETE != APPEND
        && SET != APPEND
}

/// **Variable injectivity.** Two different keyless operations, given by the encodings of their
/// parts, have different variable encodings, unless the metadata of two commits are encodings of
/// which one is a proper prefix of the other: a value codec that is not prefix-free. Nothing is
/// assumed about the codecs of values or floors.
#[allow(clippy::too_many_arguments)]
pub(crate) fn variable_injective(
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
) -> bool {
    if !fits(value_a, floor_a) || !fits(value_b, floor_b) {
        return true;
    }
    if same_operation(
        append_a, value_a, present_a, floor_a, append_b, value_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = variable(append_a, value_a, present_a, floor_a);
    let b = variable(append_b, value_b, present_b, floor_b);
    if !bytes_eq(&a, &b) {
        return true;
    }
    !append_a
        && !append_b
        && present_a
        && present_b
        && (is_prefix(value_a, value_b) || is_prefix(value_b, value_a))
}

/// **Fixed injectivity.** Two different keyless operations whose values have `value_size` bytes
/// and whose floors have 8 bytes, as the fixed codecs write them, have different fixed encodings.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fixed_injective(
    value_size: usize,
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
) -> bool {
    if !fits(value_a, floor_a)
        || !fits(value_b, floor_b)
        || value_a.len() != value_size
        || value_b.len() != value_size
        || floor_a.len() != 8
        || floor_b.len() != 8
    {
        return true;
    }
    if same_operation(
        append_a, value_a, present_a, floor_a, append_b, value_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = fixed(append_a, value_a, present_a, value_size, floor_a);
    let b = fixed(append_b, value_b, present_b, value_size, floor_b);
    !bytes_eq(&a, &b)
}
