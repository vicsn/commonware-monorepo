//! Fast Walsh-Hadamard transform modulo `GF_MODULUS`, used by `eval_poly` and the Walsh tables.
//!
//! This file depends only on `field.rs`. `verification/reed_solomon` compiles it unchanged.

use super::field::{GF_BITS, GF_ORDER, GfElement, Log, add_mod, sub_mod};
#[cfg(not(feature = "std"))]
use alloc::{vec, vec::Vec};

/// Decimation in time (DIT) Fast Walsh-Hadamard Transform modulo `GF_MODULUS`.
///
/// Entries at and after `m_truncated` must be zero. The transform is unnormalized. Applying it
/// twice multiplies every entry by `data.len()` modulo `GF_MODULUS`.
///
/// # Panics
///
/// If `data.len()` is not a power of two no larger than `GF_ORDER`, or
/// `m_truncated > data.len()`.
#[inline(always)]
pub(crate) fn fwht(data: &mut [GfElement], m_truncated: usize) {
    assert!(data.len().is_power_of_two() && data.len() <= GF_ORDER);
    assert!(m_truncated <= data.len());

    let dist = fwht_passes(data, m_truncated);

    // An odd log2(data.len()) leaves one radix-2 layer at dist == data.len() / 2.
    if dist < data.len() {
        fwht_last_layer(data, m_truncated, dist);
    }
}

/// Applies the radix-2 layers at distances `1` up to `data.len() / 2` or `data.len() / 4`, two
/// per pass.
///
/// Returns the distance of the first layer that was not applied: `data.len() / 2` if
/// `log2(data.len())` is odd and `data.len()` otherwise.
#[inline(always)]
const fn fwht_passes(data: &mut [GfElement], m_truncated: usize) -> usize {
    // A radix-8 pass (`fwht_8`) is slightly faster on x86 (AMD Ryzen 5 3600) but slower on ARM
    // (Apple silicon M1). A radix-16 pass (`fwht_16`) is always slower. See branch
    // AndersTrier/FWHT_8_and_16.
    let mut dist = 1;
    let mut dist4 = 4;
    while dist4 <= data.len() {
        let mut r = 0;
        while r < m_truncated {
            let end = r + dist;
            let mut offset = r;
            while offset != end {
                fwht_4(data, offset as u16, dist as u16);
                offset += 1;
            }
            r += dist4;
        }

        dist = dist4;
        dist4 <<= 2;
    }
    dist
}

/// Applies the radix-2 layer at distance `dist`.
#[inline(always)]
const fn fwht_last_layer(data: &mut [GfElement], m_truncated: usize, dist: usize) {
    let mut r = 0;
    while r < m_truncated {
        let mut i = r;
        while i < r + dist {
            let (sum, difference) = fwht_2(data[i], data[i + dist]);
            data[i] = sum;
            data[i + dist] = difference;
            i += 1;
        }
        r += 2 * dist;
    }
}

/// Returns `(a + b, a - b)` modulo `GF_MODULUS`.
#[inline(always)]
const fn fwht_2(a: GfElement, b: GfElement) -> (GfElement, GfElement) {
    let sum = add_mod(a, b);
    let dif = sub_mod(a, b);
    (sum, dif)
}

/// Applies the radix-2 layers at distances `dist` and `2 * dist` to the four entries
/// `data[offset + k * dist]` for `k` in `0..4`.
///
/// `offset + 3 * dist` must fit in a `u16`.
#[inline(always)]
const fn fwht_4(data: &mut [GfElement], offset: u16, dist: u16) {
    // Indices. u16 arithmetic keeps each index below GF_ORDER (u16::MAX + 1), so bounds
    // checks can be elided when `data.len() == GF_ORDER`.
    let i0 = offset as usize;
    let i1 = (offset + dist) as usize;
    let i2 = (offset + dist * 2) as usize;
    let i3 = (offset + dist * 3) as usize;

    let (s0, d0) = fwht_2(data[i0], data[i1]);
    let (s1, d1) = fwht_2(data[i2], data[i3]);
    let (s2, d2) = fwht_2(s0, s1);
    let (s3, d3) = fwht_2(d0, d1);

    data[i0] = s2;
    data[i1] = s3;
    data[i2] = d2;
    data[i3] = d3;
}

/// Returns `a * b` modulo `GF_MODULUS`, allowing both 0 and 65535 to represent zero.
#[inline(always)]
const fn mul_mod(a: GfElement, b: GfElement) -> GfElement {
    let product = a as u32 * b as u32;
    add_mod(product as GfElement, (product >> GF_BITS) as GfElement)
}

/// Multiplies each entry of `data` by the entry of `kernel` at the same position, modulo
/// `GF_MODULUS`, over the positions both have.
#[inline(always)]
const fn scale(data: &mut [GfElement], kernel: &[GfElement]) {
    let count = if data.len() < kernel.len() {
        data.len()
    } else {
        kernel.len()
    };
    let mut i = 0;
    while i < count {
        data[i] = mul_mod(data[i], kernel[i]);
        i += 1;
    }
}

/// Transforms `data`, multiplies it pointwise by `kernel` and transforms it again.
///
/// When `kernel` is the transform of a table `t`, entry `i` of the result is `data.len()` times
/// the sum over `j` of `data[j] * t[i ^ j]`, modulo `GF_MODULUS`. Entries at and after
/// `truncated_size` must be zero.
///
/// # Panics
///
/// If `data.len()` is not a power of two no larger than `GF_ORDER`, or
/// `truncated_size > data.len()`.
#[inline(always)]
pub(crate) fn convolve(data: &mut [GfElement], truncated_size: usize, kernel: &[GfElement]) {
    fwht(data, truncated_size);
    scale(data, kernel);
    fwht(data, data.len());
}

/// Returns `log2(n)` for a power of two `n`.
const fn log2(n: usize) -> u32 {
    let mut shift = 0;
    let mut rest = n;
    while rest > 1 {
        rest >>= 1;
        shift += 1;
    }
    shift
}

/// Copies the first `kernel.len()` entries of `log` to `kernel`.
const fn copy_logarithms(kernel: &mut [GfElement], log: &Log) {
    let mut i = 0;
    while i < kernel.len() {
        kernel[i] = log[i];
        i += 1;
    }
}

/// Rotates every entry of `kernel` right by `shift` bits.
const fn rotate_entries(kernel: &mut [GfElement], shift: u32) {
    let mut i = 0;
    while i < kernel.len() {
        kernel[i] = kernel[i].rotate_right(shift);
        i += 1;
    }
}

/// Writes the kernel with which [`convolve`] sums logarithms over `n = kernel.len()`
/// positions: the transform of `log[..n]` with entry zero replaced by zero, scaled by `n^-1`
/// modulo `GF_MODULUS`.
///
/// The unnormalized transform applied twice multiplies by `n`, so with this kernel entry `i`
/// of [`convolve`] is the sum over `j != i` of `data[j] * log[i ^ j]`. Multiplying by `2^j`
/// modulo `2^16 - 1` rotates left by `j` bits, so the scale is a right rotation by `log2(n)`.
/// `GF_ORDER` is one modulo `GF_MODULUS` and needs none.
///
/// # Panics
///
/// If `kernel.len()` is not a power of two no larger than `GF_ORDER`.
pub(crate) fn fill_log_walsh(kernel: &mut [GfElement], log: &Log) {
    copy_logarithms(kernel, log);
    kernel[0] = 0;
    fwht(kernel, kernel.len());

    let shift = log2(kernel.len());
    if shift < GF_BITS as u32 {
        rotate_entries(kernel, shift);
    }
}

/// Builds the Walsh kernel of the first `n` positions with [`fill_log_walsh`].
///
/// # Panics
///
/// If `n` is not a power of two no larger than `GF_ORDER`.
pub(crate) fn new_log_walsh(n: usize, log: &Log) -> Vec<GfElement> {
    let mut kernel = vec![0; n];
    fill_log_walsh(&mut kernel, log);
    kernel
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(feature = "std"))]
    use alloc::vec::Vec;
    use rand::{RngExt as _, SeedableRng};
    use rand_chacha::ChaCha8Rng;

    /// Reference radix-2 implementation of `fwht` over the whole slice.
    fn fwht_naive(data: &mut [GfElement]) {
        let mut dist = 1;
        let mut dist2 = 2;
        while dist2 <= data.len() {
            for r in (0..data.len()).step_by(dist2) {
                for offset in r..r + dist {
                    let (sum, dif) = fwht_2_naive(data[offset], data[offset + dist]);
                    data[offset] = sum;
                    data[offset + dist] = dif;
                }
            }

            dist = dist2;
            dist2 *= 2;
        }
    }

    /// Reference `fwht_2` built on wrapping `u16` arithmetic.
    fn fwht_2_naive(a: GfElement, b: GfElement) -> (GfElement, GfElement) {
        let (mut sum, sum_overflow) = a.overflowing_add(b);
        if sum_overflow {
            // `overflowing_add` reduced `sum` mod 65536. Adding one reduces it mod `GF_MODULUS`
            // (65535) instead.
            sum += 1;
        }

        let (mut dif, dif_overflow) = a.overflowing_sub(b);
        if dif_overflow {
            dif -= 1;
        }

        (sum, dif)
    }

    #[test]
    fn test_full() {
        let mut rng = ChaCha8Rng::from_seed([0; 32]);

        let mut data1 = [(); GF_ORDER].map(|_| rng.random());
        let mut data2 = data1;

        fwht(&mut data1, GF_ORDER);
        fwht_naive(&mut data2);

        assert_eq!(data1, data2);
    }

    #[test]
    fn test_truncated() {
        let mut rng = ChaCha8Rng::from_seed([0; 32]);
        let random: Vec<GfElement> = (0..GF_ORDER).map(|_| rng.random()).collect();

        for nonzero_count in [
            0,
            1,
            2,
            3,
            4,
            64,
            127,
            16384 - 1,
            16384 + 1,
            GF_ORDER / 2 - 1,
            GF_ORDER / 2,
            GF_ORDER / 2 + 1,
            GF_ORDER - 4,
            GF_ORDER - 3,
            GF_ORDER - 2,
            GF_ORDER - 1,
            GF_ORDER,
        ] {
            let mut data1 = [0; GF_ORDER];

            data1[..nonzero_count].copy_from_slice(&random[..nonzero_count]);
            let mut data2 = data1;

            fwht(&mut data1, nonzero_count);
            fwht_naive(&mut data2);

            assert_eq!(data1, data2);
        }
    }

    #[test]
    fn test_short_odd_and_even_lengths() {
        let mut rng = ChaCha8Rng::from_seed([7; 32]);
        for n in [1, 2, 4, 8, 16, 512, 1024] {
            for nonzero in [0, 1, n / 2, n] {
                let mut actual = (0..n)
                    .map(|_| rng.random::<GfElement>())
                    .collect::<Vec<_>>();
                actual[nonzero..].fill(0);
                let mut expected = actual.clone();
                fwht(&mut actual, nonzero);
                fwht_naive(&mut expected);
                assert_eq!(actual, expected, "n={n} nonzero={nonzero}");
            }
        }
    }
}
