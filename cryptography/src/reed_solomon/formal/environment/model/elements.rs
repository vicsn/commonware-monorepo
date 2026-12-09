//! Shards of one field element each, for the schedules of `engine/transform.rs`.
//!
//! Production runs the schedules on shards of chunks, where each chunk holds 32 elements. The
//! claims `chunk_mul_is_elementwise` and `chunk_mul_add_is_elementwise` show that the chunk
//! multiplications act on each element on its own. The tests check that the engines do to every
//! element of their chunks what the schedules do to these shards. That step is not proved.

use super::super::super::super::engine::{
    field::{Exp, GfElement, Log, mul},
    transform::{Butterflies, Quads, ShardXor, fft_two_layers, ifft_two_layers},
};

/// An array of shards that hold one element each, with production's tables to multiply them.
pub struct Elements<'a> {
    /// The element of each shard.
    pub data: Vec<GfElement>,
    /// Exponentiation table.
    pub exp: &'a Exp,
    /// Logarithm table.
    pub log: &'a Log,
}

/// `data[x..x + count] ^= data[y..y + count]`, in ascending order.
fn xor_range(data: &mut [GfElement], x: usize, y: usize, count: usize) {
    let mut i = 0;
    while i < count {
        let value = data[y + i];
        data[x + i] ^= value;
        i += 1;
    }
}

impl ShardXor for Elements<'_> {
    fn shard_count(&self) -> usize {
        self.data.len()
    }

    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        xor_range(&mut self.data, x, y, count);
    }

    fn xor_leaf(&mut self, base: usize) {
        let b = self.data[base + 1];
        let c = self.data[base + 2];
        let d = self.data[base + 3];
        self.data[base] ^= b ^ c;
        self.data[base + 1] = b ^ d;
        self.data[base + 2] = c ^ d;
    }
}

impl Butterflies for Elements<'_> {
    fn xor(&mut self, x: usize, y: usize) {
        let value = self.data[y];
        self.data[x] ^= value;
    }

    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let product = mul(self.data[y], log_m, self.exp, self.log);
        self.data[x] ^= product;
        let sum = self.data[x];
        self.data[y] ^= sum;
    }

    fn ifft_butterfly(&mut self, x: usize, y: usize, log_m: GfElement) {
        let value = self.data[x];
        self.data[y] ^= value;
        let product = mul(self.data[y], log_m, self.exp, self.log);
        self.data[x] ^= product;
    }
}

impl Quads for Elements<'_> {
    fn fft_quad(
        &mut self,
        pos: usize,
        dist: usize,
        log_m01: GfElement,
        log_m23: GfElement,
        log_m02: GfElement,
    ) {
        fft_two_layers(self, pos, dist, log_m01, log_m23, log_m02);
    }

    fn ifft_quad(
        &mut self,
        pos: usize,
        dist: usize,
        log_m01: GfElement,
        log_m23: GfElement,
        log_m02: GfElement,
    ) {
        ifft_two_layers(self, pos, dist, log_m01, log_m23, log_m02);
    }
}
