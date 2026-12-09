//! The field `GF(2)[x] / GF_POLYNOMIAL`, defined without tables, and the polynomials over it
//! that the additive FFT evaluates.
//!
//! A polynomial over GF(2) of degree below 16 is a `u16` whose bit `i` is the coefficient of
//! `x^i`. Adding two polynomials is XOR.

use super::{
    super::super::super::{
        engine::field::{
            CANTOR_BASIS, Exp, GF_BITS, GF_ORDER, GF_POLYNOMIAL, GfElement, Log, SHARD_CHUNK_BYTES,
            mul,
        },
        rate::schedule::Received as _,
    },
    rate::Flags,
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

/// The product of the elements `a` and `b`, by production's `mul`: zero if `b` is zero, which
/// has no logarithm.
pub const fn product(a: GfElement, b: GfElement, exp: &Exp, log: &Log) -> GfElement {
    if b == 0 {
        0
    } else {
        mul(a, log[b as usize], exp, log)
    }
}

/// The value at `x` of the polynomial vanishing on the span of the first `m` basis elements:
/// the product of `x + u` over the `2^m` elements `u` of the span, which are `0..2^m` in Cantor
/// coordinates. Requires `m < GF_BITS`.
pub const fn subspace_polynomial(m: usize, x: GfElement, exp: &Exp, log: &Log) -> GfElement {
    let size = 1usize << m;
    let mut value = 1;
    let mut u = 0;
    while u < size {
        value = product(value, x ^ (u as GfElement), exp, log);
        u += 1;
    }
    value
}

/// Coefficient `k` of what the formal derivative schedule leaves: coefficient `k` of `data`
/// plus the coefficients `k + 2^b` over the clear bits `b` of `k` with `k + 2^b` below
/// `data.len()`.
///
/// The sum without `data[k]` is coefficient `k` of the derivative of the polynomial with
/// coefficients `data` in the basis of the additive FFT, so this is coefficient `k` of the
/// polynomial plus its derivative. Requires `k < data.len() <= GF_ORDER`.
pub fn derivative_coefficient(data: &[GfElement], k: usize) -> GfElement {
    let mut value = data[k];
    let mut b = 0;
    while b < GF_BITS {
        let index = k + (1usize << b);
        if (k >> b) & 1 == 0 && index < data.len() {
            value ^= data[index];
        }
        b += 1;
    }
    value
}

/// The data production's `convolve` starts from, for the erased positions `j`: those below
/// `truncated_size` with `erased[j]`. Entry `j` is one if `j` is erased and zero otherwise.
pub fn indicator(erased: &[bool], truncated_size: usize) -> Vec<GfElement> {
    let mut data = vec![0; erased.len()];
    let mut j = 0;
    while j < erased.len() {
        if j < truncated_size && erased[j] {
            data[j] = 1;
        }
        j += 1;
    }
    data
}

/// The sum of the logarithms of `i ^ j` over the erased positions `j` other than `i`.
/// Requires `i` and `erased.len()` to be at most `GF_ORDER` and a power of two above them.
pub fn logarithm_sum(erased: &[bool], truncated_size: usize, i: usize, log: &Log) -> u64 {
    let mut sum = 0;
    let mut j = 0;
    while j < erased.len() {
        if j != i && j < truncated_size && erased[j] {
            sum += log[i ^ j] as u64;
        }
        j += 1;
    }
    sum
}

/// The product of the elements `i ^ j`, which are the differences of the points `i` and `j`,
/// over the erased positions `j` other than `i`: the value at `i` of the erasure locator if
/// `i` is not erased, and of its derivative if it is. Same requirements as [`logarithm_sum`].
pub fn locator_product(
    erased: &[bool],
    truncated_size: usize,
    i: usize,
    exp: &Exp,
    log: &Log,
) -> GfElement {
    let mut value = 1;
    let mut j = 0;
    while j < erased.len() {
        if j != i && j < truncated_size && erased[j] {
            value = product(value, (i ^ j) as GfElement, exp, log);
        }
        j += 1;
    }
    value
}

/// Term `j` of a polynomial in the novel basis at `x`: `coefficient` times the value at `x` of
/// basis polynomial `j`, which is the product of the subspace polynomials of the set bits `i`
/// of `j`. Their values are `x >> i` (`subspace_polynomial_is_shift`).
pub const fn novel_basis_term(
    coefficient: GfElement,
    j: usize,
    x: GfElement,
    exp: &Exp,
    log: &Log,
) -> GfElement {
    let mut term = coefficient;
    let mut i = 0;
    while i < GF_BITS {
        if (j >> i) & 1 == 1 {
            term = product(term, x >> i, exp, log);
        }
        i += 1;
    }
    term
}

/// The value at `x` of the polynomial with the given coefficients in the novel basis: the sum
/// of its terms. Requires at most `GF_ORDER` coefficients.
pub const fn novel_basis_eval(
    coefficients: &[GfElement],
    x: GfElement,
    exp: &Exp,
    log: &Log,
) -> GfElement {
    let mut sum = 0;
    let mut j = 0;
    while j < coefficients.len() {
        sum ^= novel_basis_term(coefficients[j], j, x, exp, log);
        j += 1;
    }
    sum
}

/// The preconditions of a transform of shards `pos..pos + size` out of `len`: those that
/// `Engine::fft` and `Engine::ifft` check, and that the block is aligned in the skew table,
/// which is that `skew_delta` is a multiple of `size`.
pub const fn transform_fits(
    len: usize,
    pos: usize,
    size: usize,
    truncated_size: usize,
    skew_delta: usize,
) -> bool {
    let aligned = size.is_power_of_two() && size <= GF_ORDER && truncated_size <= size;
    if !aligned || pos > len || size > len - pos || skew_delta > GF_ORDER - size {
        false
    } else {
        let remainder = skew_delta % size;
        remainder == 0
    }
}

/// Whether the elements `start..end` of `data` are zero.
pub const fn is_zero(data: &[GfElement], start: usize, end: usize) -> bool {
    let mut zero = true;
    let mut i = start;
    while i < end {
        if data[i] != 0 {
            zero = false;
        }
        i += 1;
    }
    zero
}

/// Whether the high-rate codec takes the counts and `chunk_size` is its chunk size: the counts
/// are those `HighRate::supports` accepts, and `chunk_size` is `recovery_count` rounded up to
/// a power of two.
pub const fn high_chunk(original_count: usize, recovery_count: usize, chunk_size: usize) -> bool {
    let counts = original_count > 0
        && recovery_count > 0
        && original_count < GF_ORDER
        && recovery_count < GF_ORDER;
    if !counts || !chunk_size.is_power_of_two() {
        false
    } else {
        recovery_count <= chunk_size
            && chunk_size / 2 < recovery_count
            && chunk_size <= GF_ORDER - original_count
    }
}

/// Whether `size` is the number of points of the high-rate decoding transforms: the end of the
/// originals, `chunk_size + original_count`, rounded up to a power of two. Requires
/// [`high_chunk`].
pub const fn high_size(original_count: usize, chunk_size: usize, size: usize) -> bool {
    let end = chunk_size + original_count;
    size.is_power_of_two() && end <= size && size / 2 < end
}

/// The number of shards of the high-rate encoder's work buffer: `original_count` rounded up to
/// a multiple of `chunk_size`, which must not be zero.
pub const fn high_encoder_work_count(original_count: usize, chunk_size: usize) -> usize {
    let last_count = original_count % chunk_size;
    if last_count == 0 {
        original_count
    } else {
        original_count - last_count + chunk_size
    }
}

/// Whether `coefficients` are those of the high-rate codeword polynomial of the first
/// `original_count` elements of `originals`, in the novel basis.
///
/// The high-rate codeword of the originals is the list of values of one polynomial: recovery
/// element `i` is its value at the point `i` and original `j` its value at the point
/// `chunk_size + j`. The polynomial has degree below `size - chunk_size`, which is what a list
/// of `size - chunk_size` coefficients in the novel basis says, and it is zero at the points
/// from `chunk_size + original_count` up to `size`. These are `size - chunk_size` values, so
/// there is exactly one such polynomial. Requires [`high_chunk`] and [`high_size`].
pub fn is_codeword_polynomial_high(
    coefficients: &[GfElement],
    originals: &[GfElement],
    original_count: usize,
    chunk_size: usize,
    size: usize,
    exp: &Exp,
    log: &Log,
) -> bool {
    let mut holds = coefficients.len() == size - chunk_size;
    let mut x = chunk_size;
    while x < size {
        let j = x - chunk_size;
        let expected = if j < original_count { originals[j] } else { 0 };
        if novel_basis_eval(coefficients, x as GfElement, exp, log) != expected {
            holds = false;
        }
        x += 1;
    }
    holds
}

/// The number of shards the high-rate decoder holds: the positions below `recovery_count`,
/// where the recovery shards go, and from `chunk_size` up to `chunk_size + original_count`,
/// where the originals go, that `received` marks.
pub fn received_count_high(
    received: &Flags,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
) -> usize {
    let end = chunk_size + original_count;
    let mut count = 0;
    let mut i = 0;
    while i < end {
        if (i < recovery_count || i >= chunk_size) && received.received(i) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Whether the low-rate codec takes the counts and `chunk_size` is its chunk size: the counts
/// are those `LowRate::supports` accepts, and `chunk_size` is `original_count` rounded up to
/// a power of two.
pub const fn low_chunk(original_count: usize, recovery_count: usize, chunk_size: usize) -> bool {
    let counts = original_count > 0
        && recovery_count > 0
        && original_count < GF_ORDER
        && recovery_count < GF_ORDER;
    if !counts || !chunk_size.is_power_of_two() {
        false
    } else {
        original_count <= chunk_size
            && chunk_size / 2 < original_count
            && chunk_size <= GF_ORDER - recovery_count
    }
}

/// Whether `size` is the number of points of the low-rate decoding transforms: the end of the
/// recovery shards, `chunk_size + recovery_count`, rounded up to a power of two. Requires
/// [`low_chunk`].
pub const fn low_size(recovery_count: usize, chunk_size: usize, size: usize) -> bool {
    let end = chunk_size + recovery_count;
    size.is_power_of_two() && end <= size && size / 2 < end
}

/// The number of shards of the low-rate encoder's work buffer: `recovery_count` rounded up to
/// a multiple of `chunk_size`, which must not be zero.
pub const fn low_encoder_work_count(recovery_count: usize, chunk_size: usize) -> usize {
    let last_count = recovery_count % chunk_size;
    if last_count == 0 {
        recovery_count
    } else {
        recovery_count - last_count + chunk_size
    }
}

/// Whether `coefficients` are those of the low-rate codeword polynomial of the first
/// `original_count` elements of `originals`, in the novel basis.
///
/// The low-rate codeword of the originals is the list of values of one polynomial: original
/// `j` is its value at the point `j` and recovery element `i` its value at the point
/// `chunk_size + i`. The polynomial has degree below `chunk_size`, which is what a list of
/// `chunk_size` coefficients in the novel basis says, and it is zero at the points from
/// `original_count` up to `chunk_size`. These are `chunk_size` values, so there is exactly one
/// such polynomial. Requires [`low_chunk`].
pub fn is_codeword_polynomial_low(
    coefficients: &[GfElement],
    originals: &[GfElement],
    original_count: usize,
    chunk_size: usize,
    exp: &Exp,
    log: &Log,
) -> bool {
    let mut holds = coefficients.len() == chunk_size;
    let mut x = 0;
    while x < chunk_size {
        let expected = if x < original_count { originals[x] } else { 0 };
        if novel_basis_eval(coefficients, x as GfElement, exp, log) != expected {
            holds = false;
        }
        x += 1;
    }
    holds
}

/// The number of shards the low-rate decoder holds: the positions below `original_count`,
/// where the originals go, and from `chunk_size` up to `chunk_size + recovery_count`, where
/// the recovery shards go, that `received` marks.
pub fn received_count_low(
    received: &Flags,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
) -> usize {
    let end = chunk_size + recovery_count;
    let mut count = 0;
    let mut i = 0;
    while i < end {
        if (i < original_count || i >= chunk_size) && received.received(i) {
            count += 1;
        }
        i += 1;
    }
    count
}
