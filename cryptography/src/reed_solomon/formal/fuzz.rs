//! Runs the claims under a fuzzer.
//!
//! [`Claim`] holds the input of one claim and [`check`] runs that claim on it, so a fuzzer
//! drives every claim through the entry point that Lean proves. The fuzz targets
//! `reed_solomon_engine` and `reed_solomon_rate` call [`fuzz_engine_claims`] and
//! [`fuzz_rate_claims`]. [`engine_claims`] and
//! [`rate_claims`] draw inputs of bounded size, and give the rate claims the codeword polynomials
//! of their originals, which [`high_coefficients`] and [`low_coefficients`] build with
//! production's transforms, so that the hypotheses of those claims hold.

use super::{
    claims::{self, inputs},
    environment::model::{elements::Elements, rate::ElementWork},
};
use crate::reed_solomon::{
    engine::{
        GF_BITS, GF_ORDER, GfElement, SHARD_CHUNK_BYTES,
        tables::{get_exp_log, get_skew},
        transform::ifft,
    },
    rate::schedule::encode_high,
};
use arbitrary::Unstructured;

/// The input of one claim.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Claim {
    /// The input of [`claims::cantor_basis_is_independent`].
    CantorBasisIsIndependent(inputs::CantorBasisIsIndependent),
    /// The input of [`claims::cantor_basis_is_cantor`].
    CantorBasisIsCantor(inputs::CantorBasisIsCantor),
    /// The input of [`claims::exp_is_power_of_x`].
    ExpIsPowerOfX(inputs::ExpIsPowerOfX),
    /// The input of [`claims::log_inverts_exp`].
    LogInvertsExp(inputs::LogInvertsExp),
    /// The input of [`claims::exp_inverts_log`].
    ExpInvertsLog(inputs::ExpInvertsLog),
    /// The input of [`claims::mul_is_polynomial_mul`].
    MulIsPolynomialMul(inputs::MulIsPolynomialMul),
    /// The input of [`claims::nonzero_has_inverse`].
    NonzeroHasInverse(inputs::NonzeroHasInverse),
    /// The input of [`claims::mul_distributes_over_xor`].
    MulDistributesOverXor(inputs::MulDistributesOverXor),
    /// The input of [`claims::mul_adds_logarithms`].
    MulAddsLogarithms(inputs::MulAddsLogarithms),
    /// The input of [`claims::add_mod_and_sub_mod_are_modular`].
    AddModAndSubModAreModular(inputs::AddModAndSubModAreModular),
    /// The input of [`claims::mul16_is_mul`].
    Mul16IsMul(inputs::Mul16IsMul),
    /// The input of [`claims::chunk_mul_is_elementwise`].
    ChunkMulIsElementwise(inputs::ChunkMulIsElementwise),
    /// The input of [`claims::chunk_mul_add_is_elementwise`].
    ChunkMulAddIsElementwise(inputs::ChunkMulAddIsElementwise),
    /// The input of [`claims::subspace_polynomial_is_shift`].
    SubspacePolynomialIsShift(inputs::SubspacePolynomialIsShift),
    /// The input of [`claims::skew_holds_shifted_offsets`].
    SkewHoldsShiftedOffsets(inputs::SkewHoldsShiftedOffsets),
    /// The input of [`claims::convolve_sums_logarithms`].
    ConvolveSumsLogarithms(inputs::ConvolveSumsLogarithms),
    /// The input of [`claims::locator_multiplies`].
    LocatorMultiplies(inputs::LocatorMultiplies),
    /// The input of [`claims::fft_evaluates_novel_basis`].
    FftEvaluatesNovelBasis(inputs::FftEvaluatesNovelBasis),
    /// The input of [`claims::ifft_interpolates_novel_basis`].
    IfftInterpolatesNovelBasis(inputs::IfftInterpolatesNovelBasis),
    /// The input of [`claims::formal_derivative_is_coefficientwise`].
    FormalDerivativeIsCoefficientwise(inputs::FormalDerivativeIsCoefficientwise),
    /// The input of [`claims::encode_high_evaluates_codeword_polynomial`].
    EncodeHighEvaluatesCodewordPolynomial(inputs::EncodeHighEvaluatesCodewordPolynomial),
    /// The input of [`claims::encode_high_is_linear`].
    EncodeHighIsLinear(inputs::EncodeHighIsLinear),
    /// The input of [`claims::decode_high_restores_erasures`].
    DecodeHighRestoresErasures(inputs::DecodeHighRestoresErasures),
    /// The input of [`claims::encode_low_evaluates_codeword_polynomial`].
    EncodeLowEvaluatesCodewordPolynomial(inputs::EncodeLowEvaluatesCodewordPolynomial),
    /// The input of [`claims::encode_low_is_linear`].
    EncodeLowIsLinear(inputs::EncodeLowIsLinear),
    /// The input of [`claims::decode_low_restores_erasures`].
    DecodeLowRestoresErasures(inputs::DecodeLowRestoresErasures),
}

/// Runs the claim that `claim` holds the input of.
pub fn check(claim: &Claim) -> bool {
    match claim {
        Claim::CantorBasisIsIndependent(input) => claims::cantor_basis_is_independent(input),
        Claim::CantorBasisIsCantor(input) => claims::cantor_basis_is_cantor(input),
        Claim::ExpIsPowerOfX(input) => claims::exp_is_power_of_x(input),
        Claim::LogInvertsExp(input) => claims::log_inverts_exp(input),
        Claim::ExpInvertsLog(input) => claims::exp_inverts_log(input),
        Claim::MulIsPolynomialMul(input) => claims::mul_is_polynomial_mul(input),
        Claim::NonzeroHasInverse(input) => claims::nonzero_has_inverse(input),
        Claim::MulDistributesOverXor(input) => claims::mul_distributes_over_xor(input),
        Claim::MulAddsLogarithms(input) => claims::mul_adds_logarithms(input),
        Claim::AddModAndSubModAreModular(input) => claims::add_mod_and_sub_mod_are_modular(input),
        Claim::Mul16IsMul(input) => claims::mul16_is_mul(input),
        Claim::ChunkMulIsElementwise(input) => claims::chunk_mul_is_elementwise(input),
        Claim::ChunkMulAddIsElementwise(input) => claims::chunk_mul_add_is_elementwise(input),
        Claim::SubspacePolynomialIsShift(input) => claims::subspace_polynomial_is_shift(input),
        Claim::SkewHoldsShiftedOffsets(input) => claims::skew_holds_shifted_offsets(input),
        Claim::ConvolveSumsLogarithms(input) => claims::convolve_sums_logarithms(input),
        Claim::LocatorMultiplies(input) => claims::locator_multiplies(input),
        Claim::FftEvaluatesNovelBasis(input) => claims::fft_evaluates_novel_basis(input),
        Claim::IfftInterpolatesNovelBasis(input) => claims::ifft_interpolates_novel_basis(input),
        Claim::FormalDerivativeIsCoefficientwise(input) => claims::formal_derivative_is_coefficientwise(input),
        Claim::EncodeHighEvaluatesCodewordPolynomial(input) => claims::encode_high_evaluates_codeword_polynomial(input),
        Claim::EncodeHighIsLinear(input) => claims::encode_high_is_linear(input),
        Claim::DecodeHighRestoresErasures(input) => claims::decode_high_restores_erasures(input),
        Claim::EncodeLowEvaluatesCodewordPolynomial(input) => claims::encode_low_evaluates_codeword_polynomial(input),
        Claim::EncodeLowIsLinear(input) => claims::encode_low_is_linear(input),
        Claim::DecodeLowRestoresErasures(input) => claims::decode_low_restores_erasures(input),
    }
}

/// Draws the inputs of the claims about the field, the `Scalar` engine and the transforms from
/// `u`, and asserts that each claim returns `true` on them.
pub fn fuzz_engine_claims(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    for claim in &engine_claims(u)? {
        assert!(check(claim));
    }
    Ok(())
}

/// Draws the inputs of the claims about the rate schedules from `u`, and asserts that each
/// claim returns `true` on them.
pub fn fuzz_rate_claims(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    for claim in &rate_claims(u)? {
        assert!(check(claim));
    }
    Ok(())
}

/// `len` values drawn from `u`.
fn values<T: for<'a> arbitrary::Arbitrary<'a>>(
    u: &mut Unstructured<'_>,
    len: usize,
) -> arbitrary::Result<Vec<T>> {
    (0..len).map(|_| u.arbitrary()).collect()
}

/// Inputs of the claims about the field, the `Scalar` engine, the Walsh transform and the
/// transforms, at sizes that keep each run short.
pub fn engine_claims(u: &mut Unstructured<'_>) -> arbitrary::Result<Vec<Claim>> {
    let a: GfElement = u.arbitrary()?;
    let b: GfElement = u.arbitrary()?;
    let log_m: GfElement = u.arbitrary()?;
    let x: [u8; SHARD_CHUNK_BYTES] = u.arbitrary()?;
    let y: [u8; SHARD_CHUNK_BYTES] = u.arbitrary()?;
    let i = u.int_in_range(0..=SHARD_CHUNK_BYTES)?;
    // The subspace polynomial costs `2^m` multiplications.
    let small_m = u.int_in_range(0..=8)?;
    let m = u.int_in_range(0..=GF_BITS)?;
    let j = u.int_in_range(0..=GF_ORDER >> (m + 1))? << (m + 1);
    let len = u.int_in_range(0..=70)?;
    let coefficients: Vec<GfElement> = values(u, len)?;
    let k = u.int_in_range(0..=coefficients.len())?;
    // The locator claims cost two transforms of `erased.len()` entries.
    let n = 1usize << u.int_in_range(0..=6)?;
    let erased: Vec<bool> = values(u, n)?;
    let truncated_size = u.int_in_range(0..=n)?;
    let position = u.int_in_range(0..=n)?;
    // The transform claims cost a transform of `size` shards.
    let size = 1usize << u.int_in_range(0..=5)?;
    let pos = u.int_in_range(0..=3)?;
    let len = pos + size + u.int_in_range(0..=2)?;
    let shards: Vec<GfElement> = values(u, len)?;
    let transform_truncated = u.int_in_range(0..=size)?;
    let skew_delta = u.int_in_range(0..=GF_ORDER / size - 1)? * size;
    let t = u.int_in_range(0..=size)?;
    let mut zero_suffix = shards.clone();
    zero_suffix[pos + transform_truncated..pos + size].fill(0);
    Ok(vec![
        Claim::CantorBasisIsIndependent(inputs::CantorBasisIsIndependent { a, b }),
        Claim::CantorBasisIsCantor(inputs::CantorBasisIsCantor { i }),
        Claim::ExpIsPowerOfX(inputs::ExpIsPowerOfX { e: a }),
        Claim::LogInvertsExp(inputs::LogInvertsExp { e: a }),
        Claim::ExpInvertsLog(inputs::ExpInvertsLog { a }),
        Claim::MulIsPolynomialMul(inputs::MulIsPolynomialMul { a, log_m }),
        Claim::NonzeroHasInverse(inputs::NonzeroHasInverse { a }),
        Claim::MulDistributesOverXor(inputs::MulDistributesOverXor { a, b, log_m }),
        Claim::MulAddsLogarithms(inputs::MulAddsLogarithms {
            a,
            log_m,
            log_n: b,
        }),
        Claim::AddModAndSubModAreModular(inputs::AddModAndSubModAreModular { a, b }),
        Claim::Mul16IsMul(inputs::Mul16IsMul { a, log_m }),
        Claim::ChunkMulIsElementwise(inputs::ChunkMulIsElementwise {
            chunk: x,
            log_m,
            i,
        }),
        Claim::ChunkMulAddIsElementwise(inputs::ChunkMulAddIsElementwise { x, y, log_m, i }),
        Claim::SubspacePolynomialIsShift(inputs::SubspacePolynomialIsShift { m: small_m, x: a }),
        Claim::SkewHoldsShiftedOffsets(inputs::SkewHoldsShiftedOffsets { m, j }),
        Claim::ConvolveSumsLogarithms(inputs::ConvolveSumsLogarithms {
            erased: erased.clone(),
            truncated_size,
            i: position,
        }),
        Claim::LocatorMultiplies(inputs::LocatorMultiplies {
            erased,
            truncated_size,
            i: position,
            a,
        }),
        Claim::FormalDerivativeIsCoefficientwise(inputs::FormalDerivativeIsCoefficientwise {
            data: coefficients,
            k,
        }),
        Claim::FftEvaluatesNovelBasis(inputs::FftEvaluatesNovelBasis {
            data: shards,
            pos,
            size,
            truncated_size: transform_truncated,
            skew_delta,
            t,
        }),
        Claim::IfftInterpolatesNovelBasis(inputs::IfftInterpolatesNovelBasis {
            data: zero_suffix,
            pos,
            size,
            truncated_size: transform_truncated,
            skew_delta,
            t,
        }),
    ])
}

/// Inputs of the claims about the rate schedules, with the codeword polynomial of the
/// originals, at sizes that keep each run to a few transforms of up to 64 shards. Low-rate
/// domains above 32 positions take the Walsh path of the erasure locator, smaller ones the direct
/// path.
pub fn rate_claims(u: &mut Unstructured<'_>) -> arbitrary::Result<Vec<Claim>> {
    let original_count = u.int_in_range(0..=12)?;
    let recovery_count = u.int_in_range(0..=8)?;
    let (chunk_size, size) = high_layout(original_count, recovery_count);
    let work: Vec<GfElement> = values(u, original_count.next_multiple_of(chunk_size))?;
    let other = values(u, work.len())?;
    let received = values(u, size)?;
    let shards = values(u, size)?;
    let coefficients = if original_count > 0 && recovery_count > 0 {
        high_coefficients(&work, original_count, recovery_count)
    } else {
        Vec::new()
    };
    let i = u.int_in_range(0..=size)?;
    let compute_recovery = u.arbitrary()?;
    let mut claims = vec![
        Claim::EncodeHighEvaluatesCodewordPolynomial(
            inputs::EncodeHighEvaluatesCodewordPolynomial {
                work: work.clone(),
                original_count,
                recovery_count,
                chunk_size,
                size,
                coefficients,
                i,
            },
        ),
        Claim::EncodeHighIsLinear(inputs::EncodeHighIsLinear {
            a: work.clone(),
            b: other,
            original_count,
            recovery_count,
            chunk_size,
            i,
        }),
        Claim::DecodeHighRestoresErasures(inputs::DecodeHighRestoresErasures {
            work,
            original_count,
            recovery_count,
            chunk_size,
            size,
            received,
            shards,
            compute_recovery,
            i,
        }),
    ];

    let original_count = u.int_in_range(0..=12)?;
    let recovery_count = u.int_in_range(0..=24)?;
    let (chunk_size, size) = low_layout(original_count, recovery_count);
    let work: Vec<GfElement> = values(u, recovery_count.next_multiple_of(chunk_size))?;
    let other = values(u, work.len())?;
    let received = values(u, size)?;
    let shards = values(u, size)?;
    let coefficients = if original_count > 0 && recovery_count > 0 {
        low_coefficients(&work, original_count)
    } else {
        Vec::new()
    };
    let i = u.int_in_range(0..=size)?;
    let compute_recovery = u.arbitrary()?;
    claims.extend([
        Claim::EncodeLowEvaluatesCodewordPolynomial(inputs::EncodeLowEvaluatesCodewordPolynomial {
            work: work.clone(),
            original_count,
            recovery_count,
            chunk_size,
            coefficients,
            i,
        }),
        Claim::EncodeLowIsLinear(inputs::EncodeLowIsLinear {
            a: work.clone(),
            b: other,
            original_count,
            recovery_count,
            chunk_size,
            i,
        }),
        Claim::DecodeLowRestoresErasures(inputs::DecodeLowRestoresErasures {
            work,
            original_count,
            recovery_count,
            chunk_size,
            size,
            received,
            shards,
            compute_recovery,
            i,
        }),
    ]);
    Ok(claims)
}

/// The chunk size and the number of decoding points of the high-rate codec.
pub fn high_layout(original_count: usize, recovery_count: usize) -> (usize, usize) {
    let chunk_size = recovery_count.next_power_of_two();
    (
        chunk_size,
        (chunk_size + original_count).next_power_of_two(),
    )
}

/// The coefficients in the novel basis of the polynomial through the high-rate codeword of the
/// originals in `work` and through zero at the remaining points below the number of decoding
/// points, by production's IFFT.
pub fn high_coefficients(
    work: &[GfElement],
    original_count: usize,
    recovery_count: usize,
) -> Vec<GfElement> {
    let tables = get_exp_log();
    let (chunk_size, size) = high_layout(original_count, recovery_count);

    // The values at all points: a whole chunk of recovery elements, the originals, zeros.
    let mut encoder = ElementWork {
        elements: Elements {
            data: work.to_vec(),
            exp: &tables.exp,
            log: &tables.log,
        },
        skew: get_skew(),
    };
    encode_high(&mut encoder, original_count, chunk_size);
    let mut values = encoder.elements.data[..chunk_size].to_vec();
    values.extend_from_slice(&work[..original_count]);
    values.resize(size, 0);

    let mut shards = Elements {
        data: values,
        exp: &tables.exp,
        log: &tables.log,
    };
    ifft(&mut shards, get_skew(), 0, size, size, 0);

    // The polynomial has degree below `size - chunk_size`.
    assert!(shards.data[size - chunk_size..].iter().all(|c| *c == 0));
    shards.data.truncate(size - chunk_size);
    shards.data
}

/// The chunk size and the number of decoding points of the low-rate codec.
pub fn low_layout(original_count: usize, recovery_count: usize) -> (usize, usize) {
    let chunk_size = original_count.next_power_of_two();
    (
        chunk_size,
        (chunk_size + recovery_count).next_power_of_two(),
    )
}

/// The coefficients in the novel basis of the polynomial through the originals in `work` and
/// through zero at the remaining points below the chunk size, by production's IFFT.
pub fn low_coefficients(work: &[GfElement], original_count: usize) -> Vec<GfElement> {
    let tables = get_exp_log();
    let chunk_size = original_count.next_power_of_two();
    let mut values = work[..original_count].to_vec();
    values.resize(chunk_size, 0);
    let mut shards = Elements {
        data: values,
        exp: &tables.exp,
        log: &tables.log,
    };
    ifft(&mut shards, get_skew(), 0, chunk_size, chunk_size, 0);
    shards.data
}
