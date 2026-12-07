use crate::reed_solomon::engine::{
    Engine, GfElement, SHARD_CHUNK_BYTES, ShardsRefMut,
    tables::{self, Exp, Log, Skew},
    transform::{self, Butterflies, ShardXor},
    utils,
};

/// Simple reference implementation of [`Engine`].
///
/// - [`Naive`] is meant for those who want to study
///   the source code to understand [`Engine`].
/// - [`Naive`] also includes some assertions
///   which are not present in other implementations.
#[derive(Clone, Copy)]
pub struct Naive {
    exp: &'static Exp,
    log: &'static Log,
    skew: &'static Skew,
}

impl Naive {
    /// Creates a new [`Naive`] and initializes its multiplication and skew [tables].
    ///
    /// Decoding builds its Walsh transform tables on first use.
    pub fn new() -> Self {
        let exp_log = tables::get_exp_log();
        let skew = tables::get_skew();

        Self {
            exp: &exp_log.exp,
            log: &exp_log.log,
            skew,
        }
    }
}

impl Engine for Naive {
    fn fft(
        &self,
        data: &mut ShardsRefMut<'_>,
        pos: usize,
        size: usize,
        truncated_size: usize,
        skew_delta: usize,
    ) {
        super::validate_transform(data, pos, size, truncated_size, skew_delta);

        let mut shards = NaiveShards {
            shards: data,
            exp: self.exp,
            log: self.log,
        };
        transform::fft_radix2(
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

        let mut shards = NaiveShards {
            shards: data,
            exp: self.exp,
            log: self.log,
        };
        transform::ifft_radix2(
            &mut shards,
            self.skew,
            pos,
            size,
            truncated_size,
            skew_delta,
        );
    }

    fn mul(&self, x: &mut [[u8; SHARD_CHUNK_BYTES]], log_m: GfElement) {
        for chunk in x.iter_mut() {
            for i in 0..SHARD_CHUNK_BYTES / 2 {
                let lo = GfElement::from(chunk[i]);
                let hi = GfElement::from(chunk[i + SHARD_CHUNK_BYTES / 2]);
                let prod = tables::mul(lo | (hi << 8), log_m, self.exp, self.log);
                chunk[i] = prod as u8;
                chunk[i + SHARD_CHUNK_BYTES / 2] = (prod >> 8) as u8;
            }
        }
    }
}

impl Default for Naive {
    fn default() -> Self {
        Self::new()
    }
}

/// Computes `x ^= y * m` for each chunk, where `m` is the field element with logarithm
/// `log_m`.
///
/// # Panics
///
/// If `x` and `y` have different lengths.
fn mul_add(
    x: &mut [[u8; SHARD_CHUNK_BYTES]],
    y: &[[u8; SHARD_CHUNK_BYTES]],
    log_m: GfElement,
    exp: &Exp,
    log: &Log,
) {
    assert_eq!(x.len(), y.len());

    for (x_chunk, y_chunk) in core::iter::zip(x.iter_mut(), y.iter()) {
        for i in 0..SHARD_CHUNK_BYTES / 2 {
            let lo = GfElement::from(y_chunk[i]);
            let hi = GfElement::from(y_chunk[i + SHARD_CHUNK_BYTES / 2]);
            let prod = tables::mul(lo | (hi << 8), log_m, exp, log);
            x_chunk[i] ^= prod as u8;
            x_chunk[i + SHARD_CHUNK_BYTES / 2] ^= (prod >> 8) as u8;
        }
    }
}

/// Shards as chunks, multiplied one element at a time through [`Exp`] and [`Log`]: what the
/// schedules of [`transform`] run on.
struct NaiveShards<'a, 'b> {
    shards: &'a mut ShardsRefMut<'b>,
    exp: &'static Exp,
    log: &'static Log,
}

impl Butterflies for NaiveShards<'_, '_> {
    fn xor(&mut self, x: usize, y: usize) {
        self.shards.xor_within(x, y, 1);
    }

    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let (a, b) = self.shards.dist2_mut(x, y - x);
        mul_add(a, b, log_m, self.exp, self.log);
        utils::xor(b, a);
    }

    fn ifft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let (a, b) = self.shards.dist2_mut(x, y - x);
        utils::xor(b, a);
        mul_add(a, b, log_m, self.exp, self.log);
    }
}
