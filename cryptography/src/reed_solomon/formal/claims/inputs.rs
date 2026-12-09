//! What each claim quantifies over, apart from production's tables, which every claim builds
//! itself.
//!
//! One struct per claim, named for it. Each field is a value the claim holds for every choice of,
//! and the claim's doc comment names it in backticks.

use super::super::super::engine::field::{GfElement, SHARD_CHUNK_BYTES};

/// The input of [`cantor_basis_is_independent`](super::cantor_basis_is_independent).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CantorBasisIsIndependent {
    /// An element, in Cantor coordinates.
    pub a: GfElement,
    /// Another element, in Cantor coordinates.
    pub b: GfElement,
}

/// The input of [`cantor_basis_is_cantor`](super::cantor_basis_is_cantor).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct CantorBasisIsCantor {
    /// The index of the basis element.
    pub i: usize,
}

/// The input of [`exp_is_power_of_x`](super::exp_is_power_of_x).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ExpIsPowerOfX {
    /// The index of the table entry.
    pub e: GfElement,
}

/// The input of [`log_inverts_exp`](super::log_inverts_exp).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct LogInvertsExp {
    /// The index of the table entry.
    pub e: GfElement,
}

/// The input of [`exp_inverts_log`](super::exp_inverts_log).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ExpInvertsLog {
    /// The element.
    pub a: GfElement,
}

/// The input of [`mul_is_polynomial_mul`](super::mul_is_polynomial_mul).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MulIsPolynomialMul {
    /// The element multiplied.
    pub a: GfElement,
    /// The logarithm of the multiplier.
    pub log_m: GfElement,
}

/// The input of [`nonzero_has_inverse`](super::nonzero_has_inverse).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct NonzeroHasInverse {
    /// The element inverted.
    pub a: GfElement,
}

/// The input of [`mul_distributes_over_xor`](super::mul_distributes_over_xor).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MulDistributesOverXor {
    /// The first summand.
    pub a: GfElement,
    /// The second summand.
    pub b: GfElement,
    /// The logarithm of the multiplier.
    pub log_m: GfElement,
}

/// The input of [`mul_adds_logarithms`](super::mul_adds_logarithms).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MulAddsLogarithms {
    /// The element multiplied.
    pub a: GfElement,
    /// The logarithm of the first multiplier.
    pub log_m: GfElement,
    /// The logarithm of the second multiplier.
    pub log_n: GfElement,
}

/// The input of [`add_mod_and_sub_mod_are_modular`](super::add_mod_and_sub_mod_are_modular).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct AddModAndSubModAreModular {
    /// The first operand.
    pub a: GfElement,
    /// The second operand.
    pub b: GfElement,
}

/// The input of [`mul16_is_mul`](super::mul16_is_mul).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Mul16IsMul {
    /// The element multiplied.
    pub a: GfElement,
    /// The logarithm of the multiplier.
    pub log_m: GfElement,
}

/// The input of [`chunk_mul_is_elementwise`](super::chunk_mul_is_elementwise).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ChunkMulIsElementwise {
    /// The chunk multiplied.
    pub chunk: [u8; SHARD_CHUNK_BYTES],
    /// The logarithm of the multiplier.
    pub log_m: GfElement,
    /// The element of the chunk checked.
    pub i: usize,
}

/// The input of [`chunk_mul_add_is_elementwise`](super::chunk_mul_add_is_elementwise).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ChunkMulAddIsElementwise {
    /// The chunk added to.
    pub x: [u8; SHARD_CHUNK_BYTES],
    /// The chunk multiplied.
    pub y: [u8; SHARD_CHUNK_BYTES],
    /// The logarithm of the multiplier.
    pub log_m: GfElement,
    /// The element of the chunks checked.
    pub i: usize,
}

/// The input of [`subspace_polynomial_is_shift`](super::subspace_polynomial_is_shift).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SubspacePolynomialIsShift {
    /// The number of basis elements spanning the subspace.
    pub m: usize,
    /// The point evaluated.
    pub x: GfElement,
}

/// The input of [`skew_holds_shifted_offsets`](super::skew_holds_shifted_offsets).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct SkewHoldsShiftedOffsets {
    /// The layer of the transform.
    pub m: usize,
    /// The offset of the block.
    pub j: usize,
}

/// The input of [`convolve_sums_logarithms`](super::convolve_sums_logarithms).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ConvolveSumsLogarithms {
    /// Which positions are erased; its length is the number of positions.
    pub erased: Vec<bool>,
    /// The number of positions the transform reads.
    pub truncated_size: usize,
    /// The position checked.
    pub i: usize,
}

/// The input of [`locator_multiplies`](super::locator_multiplies).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct LocatorMultiplies {
    /// Which positions are erased; its length is the number of positions.
    pub erased: Vec<bool>,
    /// The number of positions the transform reads.
    pub truncated_size: usize,
    /// The position checked.
    pub i: usize,
    /// The element multiplied.
    pub a: GfElement,
}

/// The input of [`fft_evaluates_novel_basis`](super::fft_evaluates_novel_basis).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FftEvaluatesNovelBasis {
    /// The shards, one element each.
    pub data: Vec<GfElement>,
    /// The first shard of the block.
    pub pos: usize,
    /// The number of shards in the block.
    pub size: usize,
    /// The number of shards of the block the transform reads or writes.
    pub truncated_size: usize,
    /// The offset of the block in the skew table.
    pub skew_delta: usize,
    /// The point checked, relative to the block.
    pub t: usize,
}

/// The input of [`ifft_interpolates_novel_basis`](super::ifft_interpolates_novel_basis).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct IfftInterpolatesNovelBasis {
    /// The shards, one element each.
    pub data: Vec<GfElement>,
    /// The first shard of the block.
    pub pos: usize,
    /// The number of shards in the block.
    pub size: usize,
    /// The number of shards of the block the transform reads or writes.
    pub truncated_size: usize,
    /// The offset of the block in the skew table.
    pub skew_delta: usize,
    /// The point checked, relative to the block.
    pub t: usize,
}

/// The input of [`formal_derivative_is_coefficientwise`](super::formal_derivative_is_coefficientwise).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FormalDerivativeIsCoefficientwise {
    /// The coefficients, one per shard.
    pub data: Vec<GfElement>,
    /// The shard checked.
    pub k: usize,
}

/// The input of [`encode_high_evaluates_codeword_polynomial`](super::encode_high_evaluates_codeword_polynomial).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct EncodeHighEvaluatesCodewordPolynomial {
    /// The encoder's work buffer.
    pub work: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The number of decoding points.
    pub size: usize,
    /// The codeword polynomial, in the novel basis.
    pub coefficients: Vec<GfElement>,
    /// The recovery shard checked.
    pub i: usize,
}

/// The input of [`encode_high_is_linear`](super::encode_high_is_linear).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct EncodeHighIsLinear {
    /// The first work buffer.
    pub a: Vec<GfElement>,
    /// The second work buffer.
    pub b: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The recovery shard checked.
    pub i: usize,
}

/// The input of [`decode_high_restores_erasures`](super::decode_high_restores_erasures).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct DecodeHighRestoresErasures {
    /// The encoder's work buffer.
    pub work: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The number of decoding points.
    pub size: usize,
    /// Which positions of the decoder's work buffer hold a received shard.
    pub received: Vec<bool>,
    /// The decoder's work buffer before the received shards are put in.
    pub shards: Vec<GfElement>,
    /// Whether the decoder restores the missing recovery shards.
    pub compute_recovery: bool,
    /// The position checked.
    pub i: usize,
}

/// The input of [`encode_low_evaluates_codeword_polynomial`](super::encode_low_evaluates_codeword_polynomial).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct EncodeLowEvaluatesCodewordPolynomial {
    /// The encoder's work buffer.
    pub work: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The codeword polynomial, in the novel basis.
    pub coefficients: Vec<GfElement>,
    /// The recovery shard checked.
    pub i: usize,
}

/// The input of [`encode_low_is_linear`](super::encode_low_is_linear).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct EncodeLowIsLinear {
    /// The first work buffer.
    pub a: Vec<GfElement>,
    /// The second work buffer.
    pub b: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The recovery shard checked.
    pub i: usize,
}

/// The input of [`decode_low_restores_erasures`](super::decode_low_restores_erasures).
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct DecodeLowRestoresErasures {
    /// The encoder's work buffer.
    pub work: Vec<GfElement>,
    /// The number of original shards.
    pub original_count: usize,
    /// The number of recovery shards.
    pub recovery_count: usize,
    /// The chunk size of the layout.
    pub chunk_size: usize,
    /// The number of decoding points.
    pub size: usize,
    /// Which positions of the decoder's work buffer hold a received shard.
    pub received: Vec<bool>,
    /// The decoder's work buffer before the received shards are put in.
    pub shards: Vec<GfElement>,
    /// Whether the decoder restores the missing recovery shards.
    pub compute_recovery: bool,
    /// The position checked.
    pub i: usize,
}
