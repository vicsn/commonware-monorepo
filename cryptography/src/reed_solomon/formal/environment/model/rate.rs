//! The work buffer of the rate schedules on shards of one field element each.
//!
//! [`ElementWork`] implements `rate/schedule.rs`'s `Work` with the `Scalar` transform schedules of
//! `engine/transform.rs` and production's `mul`, and [`Flags`] implements `Received`. The tests
//! check that the public encoders and decoders do to every element of their shards what the
//! schedules do to these. That step is not proved.

use super::{
    super::super::super::{
        engine::{
            field::{GfElement, Skew, mul},
            fwht,
            transform::{self, ShardXor},
        },
        rate::schedule::{Received, Work, indicator_high, indicator_low, negate_logs},
    },
    elements::Elements,
};

/// Shards of one element each, with the skew table that the transforms read.
pub struct ElementWork<'a> {
    /// The shards and the multiplication tables.
    pub elements: Elements<'a>,
    /// Logarithms of the butterfly coefficients.
    pub skew: &'a Skew,
}

/// `data[start..end] = 0`
fn zero_range(data: &mut [GfElement], start: usize, end: usize) {
    let mut i = start;
    while i < end {
        data[i] = 0;
        i += 1;
    }
}

/// `data[dest + i] = data[src + i]` for `i` in `0..count`, in ascending order.
///
/// This copies the source range when the ranges are disjoint or `dest <= src`.
fn copy_range(data: &mut [GfElement], src: usize, dest: usize, count: usize) {
    let mut i = 0;
    while i < count {
        let value = data[src + i];
        data[dest + i] = value;
        i += 1;
    }
}

impl Work for ElementWork<'_> {
    fn shard_count(&self) -> usize {
        self.elements.data.len()
    }

    fn zero(&mut self, start: usize, end: usize) {
        zero_range(&mut self.elements.data, start, end);
    }

    fn clear(&mut self, i: usize) {
        self.elements.data[i] = 0;
    }

    fn mul(&mut self, i: usize, log_m: GfElement) {
        let value = self.elements.data[i];
        self.elements.data[i] = mul(value, log_m, self.elements.exp, self.elements.log);
    }

    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        ShardXor::xor_within(&mut self.elements, x, y, count);
    }

    fn copy_within(&mut self, src: usize, dest: usize, count: usize) {
        copy_range(&mut self.elements.data, src, dest, count);
    }

    fn fft(&mut self, pos: usize, size: usize, truncated_size: usize, skew_delta: usize) {
        transform::fft(
            &mut self.elements,
            self.skew,
            pos,
            size,
            truncated_size,
            skew_delta,
        );
    }

    fn ifft(&mut self, pos: usize, size: usize, truncated_size: usize, skew_delta: usize) {
        transform::ifft(
            &mut self.elements,
            self.skew,
            pos,
            size,
            truncated_size,
            skew_delta,
        );
    }

    fn formal_derivative(&mut self) {
        transform::formal_derivative(&mut self.elements, 0);
    }
}

/// Received flags by work position.
pub struct Flags {
    /// Whether each position holds a received shard.
    pub data: Vec<bool>,
}

impl Received for Flags {
    fn received(&self, i: usize) -> bool {
        i < self.data.len() && self.data[i]
    }
}

/// The logarithms of the high-rate erasure locator, as `rate_high::eval_erasures` computes them:
/// the indicator of the erased positions convolved with `kernel`.
///
/// `erasures` must be zeroed and hold the domain end rounded up to a power of two entries.
/// Production passes the Walsh transform of the logarithm table for that length as `kernel`.
pub fn locator_high(
    erasures: &mut [GfElement],
    original_count: usize,
    recovery_count: usize,
    received: &Flags,
    kernel: &[GfElement],
) {
    let end = indicator_high(erasures, original_count, recovery_count, received);
    fwht::convolve(erasures, end, kernel);
}

/// The logarithms of the low-rate erasure locator, as `rate_low::eval_walsh` computes them: the
/// indicator of the known positions convolved with `kernel`, negated.
///
/// `erasures` must be zeroed and hold the domain end rounded up to a power of two entries.
/// Production passes the Walsh transform of the logarithm table for that length as `kernel`.
pub fn locator_low(
    erasures: &mut [GfElement],
    original_count: usize,
    recovery_count: usize,
    received: &Flags,
    kernel: &[GfElement],
) {
    let end = indicator_low(erasures, original_count, recovery_count, received);
    fwht::convolve(erasures, end, kernel);
    negate_logs(erasures, end);
}
