//! Helpers for implementing the [`Engine`] trait.
//!
//! [`Engine`]: crate::reed_solomon::engine::Engine

use crate::reed_solomon::engine::{
    GF_ORDER, GfElement, SHARD_CHUNK_BYTES, ShardsRefMut, fwht, tables, transform,
};
#[cfg(target_arch = "x86")]
use core::arch::x86::{_mm512_loadu_si512, _mm512_storeu_si512, _mm512_xor_si512};
#[cfg(target_arch = "x86_64")]
use core::arch::x86_64::{_mm512_loadu_si512, _mm512_storeu_si512, _mm512_xor_si512};
use core::iter::zip;

/// Evaluate Polynomial using Fast Walsh-Hadamard Transform (FWHT).
///
/// This function is designed to be inlined and be compiled with SIMD
/// features enabled within an Engine's implementation of `eval_poly`.
///
/// See `Avx2` for an example on how to do this.
///
/// Entries at and after `truncated_size` must be zero.
///
/// # Panics
///
/// If `truncated_size > GF_ORDER`.
#[inline(always)]
pub fn eval_poly(erasures: &mut [GfElement; GF_ORDER], truncated_size: usize) {
    assert!(truncated_size <= GF_ORDER);
    fwht::convolve(erasures, truncated_size, tables::get_log_walsh());
}

/// `x[] ^= y[]`
///
/// # Panics
///
/// If `xs.len() != ys.len()`.
#[inline(always)]
pub fn xor(xs: &mut [[u8; SHARD_CHUNK_BYTES]], ys: &[[u8; SHARD_CHUNK_BYTES]]) {
    assert_eq!(xs.len(), ys.len());

    for (x_chunk, y_chunk) in zip(xs.iter_mut(), ys.iter()) {
        for (x, y) in zip(x_chunk.iter_mut(), y_chunk.iter()) {
            *x ^= y;
        }
    }
}

/// `data[x .. x + count] ^= data[y .. y + count]`
///
/// # Panics
///
/// If either range extends beyond `data.len()` or the ranges overlap.
#[inline(always)]
pub fn xor_within(data: &mut ShardsRefMut<'_>, x: usize, y: usize, count: usize) {
    let (xs, ys) = data.flat2_mut(x, y, count);
    xor(xs, ys);
}

/// XOR-convolve `data` with the field logarithm table over its first `data.len()` positions.
///
/// Matches the first `data.len()` outputs of [`eval_poly`] on `data` zero-extended, modulo
/// `GF_MODULUS`, because `i ^ j < data.len()` for all `i, j < data.len()`. Entries at and
/// after `truncated_size` must be zero.
///
/// # Panics
///
/// If `data.len()` is not a power of two below `GF_ORDER`, or `truncated_size > data.len()`.
pub(crate) fn eval_poly_short(data: &mut [GfElement], truncated_size: usize) {
    let n = data.len();
    assert!(n.is_power_of_two() && n < GF_ORDER && truncated_size <= n);
    let kernel = tables::get_short_log_walsh(n);
    fwht::convolve(data, truncated_size, kernel);
}

/// Formal derivative, in place.
///
/// [`transform::formal_derivative`] describes the schedule and runs it in blocks of four shards.
/// Passes with `w` below 16 stay inside one aligned block of 16 shards, so the AVX-512 leaf
/// computes them together from its loaded inputs, after the pass at `i = base`.
///
/// The 16-shard AVX-512 leaf depends only on the CPU, not on the selected `Engine`. When the
/// `Avx512` engine's feature check passes (AVX-512F and GFNI), rate decoders for every engine,
/// including `Naive` and `Scalar`, use it for blocks that meet the guard below.
pub(crate) fn formal_derivative(data: &mut ShardsRefMut<'_>) {
    // Blocks of 16 shards use the AVX-512 leaf when each shard spans at least 512 bytes.
    // Shorter shards and shard lengths that are a multiple of 4 KiB favor the four-way leaf.
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    let fused16_end = if data.len() >= 16
        && data[0].len() >= 512 / SHARD_CHUNK_BYTES
        && !data[0].len().is_multiple_of(4096 / SHARD_CHUNK_BYTES)
        && super::cpu_features::avx512()
    {
        data.len() / 16 * 16
    } else {
        0
    };
    #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
    let fused16_end = 0;

    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    for base in (0..fused16_end).step_by(16) {
        // The pass at `base` reads the whole block, so it runs before the block's leaf passes.
        if base != 0 {
            let width = 1 << base.trailing_zeros();
            let count = width.min(data.len() - base);
            xor_within(data, base - width, base, count);
        }

        // SAFETY: `fused16_end` is nonzero only when `cpu_features::avx512()` holds, which
        // includes AVX-512F.
        unsafe { formal_derivative_16_avx512(data, base) };
    }

    transform::formal_derivative(data, fused16_end);
}

/// Applies leaf passes `base + 1..base + 16` of `formal_derivative` to the 16 shards starting
/// at `base`.
///
/// Output `k` is input `k` XOR input `k + 2^b` for each clear bit `b < 4` of `k`. Shard 15
/// has no clear bit and is not stored. All 16 inputs are loaded before the first store.
///
/// # Panics
///
/// If `base + 16 > data.len()`.
///
/// # Safety
///
/// The CPU must support AVX-512F.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx512f")]
unsafe fn formal_derivative_16_avx512(data: &mut ShardsRefMut<'_>, base: usize) {
    macro_rules! vxor {
        ($first:ident, $second:ident $(, $next:ident)*) => {{
            let value = _mm512_xor_si512($first, $second);
            $(let value = _mm512_xor_si512(value, $next);)*
            value
        }};
    }

    let (_, mut suffix) = data.split_at_mut(base);
    let (mut block, _) = suffix.split_at_mut(16);
    for chunk in 0..block[0].len() {
        // SAFETY: The caller guarantees AVX-512F support. Each `block[i][chunk]` is a 64-byte
        // array, and the unaligned loads and stores accept any alignment.
        unsafe {
            let s0 = _mm512_loadu_si512(block[0][chunk].as_ptr().cast());
            let s1 = _mm512_loadu_si512(block[1][chunk].as_ptr().cast());
            let s2 = _mm512_loadu_si512(block[2][chunk].as_ptr().cast());
            let s3 = _mm512_loadu_si512(block[3][chunk].as_ptr().cast());
            let s4 = _mm512_loadu_si512(block[4][chunk].as_ptr().cast());
            let s5 = _mm512_loadu_si512(block[5][chunk].as_ptr().cast());
            let s6 = _mm512_loadu_si512(block[6][chunk].as_ptr().cast());
            let s7 = _mm512_loadu_si512(block[7][chunk].as_ptr().cast());
            let s8 = _mm512_loadu_si512(block[8][chunk].as_ptr().cast());
            let s9 = _mm512_loadu_si512(block[9][chunk].as_ptr().cast());
            let s10 = _mm512_loadu_si512(block[10][chunk].as_ptr().cast());
            let s11 = _mm512_loadu_si512(block[11][chunk].as_ptr().cast());
            let s12 = _mm512_loadu_si512(block[12][chunk].as_ptr().cast());
            let s13 = _mm512_loadu_si512(block[13][chunk].as_ptr().cast());
            let s14 = _mm512_loadu_si512(block[14][chunk].as_ptr().cast());
            let s15 = _mm512_loadu_si512(block[15][chunk].as_ptr().cast());

            _mm512_storeu_si512(
                block[0][chunk].as_mut_ptr().cast(),
                vxor!(s0, s1, s2, s4, s8),
            );
            _mm512_storeu_si512(block[1][chunk].as_mut_ptr().cast(), vxor!(s1, s3, s5, s9));
            _mm512_storeu_si512(block[2][chunk].as_mut_ptr().cast(), vxor!(s2, s3, s6, s10));
            _mm512_storeu_si512(block[3][chunk].as_mut_ptr().cast(), vxor!(s3, s7, s11));
            _mm512_storeu_si512(block[4][chunk].as_mut_ptr().cast(), vxor!(s4, s5, s6, s12));
            _mm512_storeu_si512(block[5][chunk].as_mut_ptr().cast(), vxor!(s5, s7, s13));
            _mm512_storeu_si512(block[6][chunk].as_mut_ptr().cast(), vxor!(s6, s7, s14));
            _mm512_storeu_si512(block[7][chunk].as_mut_ptr().cast(), vxor!(s7, s15));
            _mm512_storeu_si512(block[8][chunk].as_mut_ptr().cast(), vxor!(s8, s9, s10, s12));
            _mm512_storeu_si512(block[9][chunk].as_mut_ptr().cast(), vxor!(s9, s11, s13));
            _mm512_storeu_si512(block[10][chunk].as_mut_ptr().cast(), vxor!(s10, s11, s14));
            _mm512_storeu_si512(block[11][chunk].as_mut_ptr().cast(), vxor!(s11, s15));
            _mm512_storeu_si512(block[12][chunk].as_mut_ptr().cast(), vxor!(s12, s13, s14));
            _mm512_storeu_si512(block[13][chunk].as_mut_ptr().cast(), vxor!(s13, s15));
            _mm512_storeu_si512(block[14][chunk].as_mut_ptr().cast(), vxor!(s14, s15));
        }
    }
}
