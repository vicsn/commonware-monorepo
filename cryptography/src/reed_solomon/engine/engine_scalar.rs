use crate::reed_solomon::engine::{
    Engine, GfElement, SHARD_CHUNK_BYTES, ShardsRefMut,
    field::{self, Mul16Entry},
    tables::{self, Mul16, Skew},
    transform::{self, Butterflies, Quads, ShardXor},
    utils,
};
use core::iter::zip;

/// Portable [`Engine`] without SIMD.
///
/// [`Scalar`] works on all CPUs. It multiplies one field element at a time with four lookups in
/// the nibble tables of [`Mul16`].
#[derive(Clone, Copy)]
pub struct Scalar {
    mul16: &'static Mul16,
    skew: &'static Skew,
}

impl Scalar {
    /// Creates a new [`Scalar`] and initializes its multiplication and skew [tables].
    ///
    /// Decoding builds its Walsh transform tables on first use.
    pub fn new() -> Self {
        let mul16 = tables::get_mul16();
        let skew = tables::get_skew();

        Self { mul16, skew }
    }
}

impl Engine for Scalar {
    fn fft(
        &self,
        data: &mut ShardsRefMut<'_>,
        pos: usize,
        size: usize,
        truncated_size: usize,
        skew_delta: usize,
    ) {
        super::validate_transform(data, pos, size, truncated_size, skew_delta);
        let mut shards = ScalarShards {
            shards: data,
            mul16: self.mul16,
        };
        transform::fft(
            &mut shards,
            self.skew,
            pos,
            size,
            truncated_size,
            skew_delta,
        );
    }

    fn ifft(
        &self,
        data: &mut ShardsRefMut<'_>,
        pos: usize,
        size: usize,
        truncated_size: usize,
        skew_delta: usize,
    ) {
        super::validate_transform(data, pos, size, truncated_size, skew_delta);
        let mut shards = ScalarShards {
            shards: data,
            mul16: self.mul16,
        };
        transform::ifft(
            &mut shards,
            self.skew,
            pos,
            size,
            truncated_size,
            skew_delta,
        );
    }

    fn mul(&self, x: &mut [[u8; SHARD_CHUNK_BYTES]], log_m: GfElement) {
        let lut = &self.mul16[log_m as usize];

        for x_chunk in x.iter_mut() {
            field::mul16_chunk(lut, x_chunk);
        }
    }
}

impl Default for Scalar {
    fn default() -> Self {
        Self::new()
    }
}

/// Computes `x ^= y * m` for each chunk, where `m` is the multiplier of `lut`.
///
/// Processes `min(x.len(), y.len())` chunks.
fn mul_add(lut: &Mul16Entry, x: &mut [[u8; SHARD_CHUNK_BYTES]], y: &[[u8; SHARD_CHUNK_BYTES]]) {
    for (x_chunk, y_chunk) in zip(x.iter_mut(), y.iter()) {
        field::mul16_add_chunk(lut, x_chunk, y_chunk);
    }
}

/// One shard as chunks.
type Shard = [[u8; SHARD_CHUNK_BYTES]];

/// `x ^= y * m`, then `y ^= x`, where `m` is the multiplier of `lut`.
#[inline(always)]
fn fft_butterfly(lut: &Mul16Entry, x: &mut Shard, y: &mut Shard) {
    mul_add(lut, x, y);
    utils::xor(y, x);
}

/// `y ^= x`, then `x ^= y * m`, where `m` is the multiplier of `lut`.
#[inline(always)]
fn ifft_butterfly(lut: &Mul16Entry, x: &mut Shard, y: &mut Shard) {
    utils::xor(y, x);
    mul_add(lut, x, y);
}

/// Shards as chunks, multiplied through [`Mul16`]: what the schedules of [`transform`] run on.
struct ScalarShards<'a, 'b> {
    shards: &'a mut ShardsRefMut<'b>,
    mul16: &'static Mul16,
}

impl ShardXor for ScalarShards<'_, '_> {
    #[inline(always)]
    fn shard_count(&self) -> usize {
        self.shards.shard_count()
    }

    #[inline(always)]
    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        self.shards.xor_within(x, y, count);
    }

    #[inline(always)]
    fn xor_leaf(&mut self, base: usize) {
        self.shards.xor_leaf(base);
    }
}

impl Butterflies for ScalarShards<'_, '_> {
    #[inline(always)]
    fn xor(&mut self, x: usize, y: usize) {
        self.shards.xor_within(x, y, 1);
    }

    #[inline(always)]
    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let (x, y) = self.shards.dist2_mut(x, y - x);
        fft_butterfly(&self.mul16[log_m as usize], x, y);
    }

    #[inline(always)]
    fn ifft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let (x, y) = self.shards.dist2_mut(x, y - x);
        ifft_butterfly(&self.mul16[log_m as usize], x, y);
    }
}

impl Quads for ScalarShards<'_, '_> {
    #[inline(always)]
    fn fft_quad(
        &mut self,
        pos: usize,
        dist: usize,
        log_m01: GfElement,
        log_m23: GfElement,
        log_m02: GfElement,
    ) {
        let (s0, s1, s2, s3) = self.shards.dist4_mut(pos, dist);
        let mut quad = ScalarQuad {
            shards: [s0, s1, s2, s3],
            mul16: self.mul16,
        };
        transform::fft_two_layers(&mut quad, 0, 1, log_m01, log_m23, log_m02);
    }

    #[inline(always)]
    fn ifft_quad(
        &mut self,
        pos: usize,
        dist: usize,
        log_m01: GfElement,
        log_m23: GfElement,
        log_m02: GfElement,
    ) {
        let (s0, s1, s2, s3) = self.shards.dist4_mut(pos, dist);
        let mut quad = ScalarQuad {
            shards: [s0, s1, s2, s3],
            mul16: self.mul16,
        };
        transform::ifft_two_layers(&mut quad, 0, 1, log_m01, log_m23, log_m02);
    }
}

/// The four shards that a two-layer butterfly combines, borrowed once and addressed as shards
/// `0..4`.
struct ScalarQuad<'a> {
    shards: [&'a mut Shard; 4],
    mul16: &'static Mul16,
}

impl ScalarQuad<'_> {
    /// Returns shards `x` and `y`, for `x != y`.
    #[inline(always)]
    const fn pair(&mut self, x: usize, y: usize) -> (&mut Shard, &mut Shard) {
        if x < y {
            let (head, tail) = self.shards.split_at_mut(y);
            (&mut *head[x], &mut *tail[0])
        } else {
            let (head, tail) = self.shards.split_at_mut(x);
            (&mut *tail[0], &mut *head[y])
        }
    }
}

impl Butterflies for ScalarQuad<'_> {
    #[inline(always)]
    fn xor(&mut self, x: usize, y: usize) {
        let (x, y) = self.pair(x, y);
        utils::xor(x, y);
    }

    #[inline(always)]
    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let lut = &self.mul16[log_m as usize];
        let (x, y) = self.pair(x, y);
        fft_butterfly(lut, x, y);
    }

    #[inline(always)]
    fn ifft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let lut = &self.mul16[log_m as usize];
        let (x, y) = self.pair(x, y);
        ifft_butterfly(lut, x, y);
    }
}

#[cfg(test)]
mod tests {
    use crate::reed_solomon::engine::{Engine, Naive, SHARD_CHUNK_BYTES, Scalar};
    #[cfg(not(feature = "std"))]
    use alloc::vec;
    use rand::{Rng, RngExt as _, SeedableRng};
    use rand_chacha::ChaCha8Rng;

    #[test]
    fn mul() {
        let naive = Naive::default();
        let scalar = Scalar::default();

        let mut rng = ChaCha8Rng::from_seed([0; 32]);

        for shard_chunks in 0..6 {
            let mut data_scalar = vec![[0; SHARD_CHUNK_BYTES]; shard_chunks];
            rng.fill_bytes(data_scalar.as_flattened_mut());
            let mut data_naive = data_scalar.clone();

            let log_m = rng.random();

            scalar.mul(&mut data_scalar, log_m);
            naive.mul(&mut data_naive, log_m);

            assert_eq!(data_scalar, data_naive);
        }
    }
}
