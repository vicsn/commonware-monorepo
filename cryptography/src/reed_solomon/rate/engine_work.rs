//! Production's work buffer for the schedules of `schedule.rs`: an engine and chunked shards.

use crate::reed_solomon::{
    engine::{self, Engine, GfElement, SHARD_CHUNK_BYTES, ShardsRefMut},
    rate::schedule::{Received, Work},
};
use fixedbitset::FixedBitSet;

/// Shards transformed and multiplied by `engine`.
pub(crate) struct EngineWork<'a, 'b, E: Engine> {
    engine: &'a E,
    shards: ShardsRefMut<'b>,
}

impl<'a, 'b, E: Engine> EngineWork<'a, 'b, E> {
    /// Pairs `shards` with the engine that operates on them.
    pub(crate) const fn new(engine: &'a E, shards: ShardsRefMut<'b>) -> Self {
        Self { engine, shards }
    }
}

impl<E: Engine> Work for EngineWork<'_, '_, E> {
    #[inline(always)]
    fn shard_count(&self) -> usize {
        self.shards.len()
    }

    #[inline(always)]
    fn zero(&mut self, start: usize, end: usize) {
        self.shards.zero(start..end);
    }

    #[inline(always)]
    fn clear(&mut self, i: usize) {
        self.shards[i].fill([0; SHARD_CHUNK_BYTES]);
    }

    #[inline(always)]
    fn mul(&mut self, i: usize, log_m: GfElement) {
        self.engine.mul(&mut self.shards[i], log_m);
    }

    #[inline(always)]
    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        engine::xor_within(&mut self.shards, x, y, count);
    }

    #[inline(always)]
    fn copy_within(&mut self, src: usize, dest: usize, count: usize) {
        self.shards.copy_within(src, dest, count);
    }

    #[inline(always)]
    fn fft(&mut self, pos: usize, size: usize, truncated_size: usize, skew_delta: usize) {
        self.engine
            .fft(&mut self.shards, pos, size, truncated_size, skew_delta);
    }

    #[inline(always)]
    fn ifft(&mut self, pos: usize, size: usize, truncated_size: usize, skew_delta: usize) {
        self.engine
            .ifft(&mut self.shards, pos, size, truncated_size, skew_delta);
    }

    #[inline(always)]
    fn formal_derivative(&mut self) {
        engine::formal_derivative(&mut self.shards);
    }
}

impl Received for FixedBitSet {
    #[inline(always)]
    fn received(&self, i: usize) -> bool {
        self[i]
    }
}
