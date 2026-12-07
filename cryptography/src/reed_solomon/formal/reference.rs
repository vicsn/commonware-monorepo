//! The field GF(2)[x] / `GF_POLYNOMIAL`, defined without tables.
//!
//! A polynomial over GF(2) of degree below 16 is a `u16` whose bit `i` is the coefficient of
//! `x^i`. Adding two polynomials is XOR.

use super::super::engine::field::{
    CANTOR_BASIS, GF_BITS, GF_ORDER, GF_POLYNOMIAL, GfElement, SHARD_CHUNK_BYTES,
};

/// The polynomial `x`.
pub const X: GfElement = 2;

/// Multiplies the polynomial `a` by `x` modulo `GF_POLYNOMIAL`.
pub const fn times_x(a: GfElement) -> GfElement {
    let shifted = (a as usize) << 1;
    if shifted >= GF_ORDER {
        // The product has degree 16: subtract the polynomial once.
        (shifted ^ GF_POLYNOMIAL) as GfElement
    } else {
        shifted as GfElement
    }
}

/// Multiplies the polynomials `a` and `b` modulo `GF_POLYNOMIAL`: the sum of `a * x^i` over the
/// set bits `i` of `b`.
pub const fn polynomial_mul(a: GfElement, b: GfElement) -> GfElement {
    let mut product = 0;
    // `a * x^i` modulo `GF_POLYNOMIAL`.
    let mut shifted = a;
    let mut i = 0;
    while i < GF_BITS {
        if (b >> i) & 1 == 1 {
            product ^= shifted;
        }
        shifted = times_x(shifted);
        i += 1;
    }
    product
}

/// The polynomial of the element with Cantor-basis coordinates `value`: the sum of
/// `CANTOR_BASIS[i]` over the set bits `i` of `value`.
pub const fn cantor_to_polynomial(value: GfElement) -> GfElement {
    let mut polynomial = 0;
    let mut i = 0;
    while i < GF_BITS {
        if (value >> i) & 1 == 1 {
            polynomial ^= CANTOR_BASIS[i];
        }
        i += 1;
    }
    polynomial
}

/// Element `i` of a chunk: its low byte is byte `i` and its high byte is byte
/// `i + SHARD_CHUNK_BYTES / 2`.
pub const fn element(chunk: &[u8; SHARD_CHUNK_BYTES], i: usize) -> GfElement {
    chunk[i] as GfElement | ((chunk[i + SHARD_CHUNK_BYTES / 2] as GfElement) << 8)
}
