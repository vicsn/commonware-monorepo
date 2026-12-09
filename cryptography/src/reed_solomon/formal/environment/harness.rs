//! Builds production's tables for the claims.

use super::{
    super::super::{
        engine::{
            field::{
                Exp, GF_MODULUS, GF_ORDER, GfElement, Log, Mul16Entry, Skew, fill_exp_log,
                fill_mul16_entry, fill_skew,
            },
            fwht::fill_log_walsh,
        },
        rate::schedule::{DIRECT_EVALUATION_LIMIT, Received as _, locator_direct},
    },
    model::rate::{Flags, locator_low},
};

/// Production's [`Exp`] and [`Log`] tables, on the heap as production keeps them.
pub struct Tables {
    /// Exponentiation table.
    pub exp: Box<Exp>,
    /// Logarithm table.
    pub log: Box<Log>,
}

/// Runs production's table generation.
pub fn tables() -> Tables {
    let mut exp = Box::new([0; GF_ORDER]);
    let mut log = Box::new([0; GF_ORDER]);
    fill_exp_log(&mut exp, &mut log);
    Tables { exp, log }
}

/// Runs production's generation of the `Scalar` engine's lookups for the multiplier with
/// logarithm `log_m`.
pub fn mul16_entry(log_m: GfElement, tables: &Tables) -> Mul16Entry {
    let mut lut = [[0; 16]; 4];
    fill_mul16_entry(&mut lut, log_m, &tables.exp, &tables.log);
    lut
}

/// Runs production's generation of the skew table, on a zeroed table as production does.
pub fn skew(tables: &Tables) -> Box<Skew> {
    let mut skew = Box::new([0; GF_MODULUS as usize]);
    fill_skew(&mut skew, &tables.exp, &tables.log);
    skew
}

/// Runs production's generation of the Walsh kernel for `n` positions, on a zeroed kernel as
/// production does.
pub fn log_walsh(n: usize, tables: &Tables) -> Vec<GfElement> {
    let mut kernel = vec![0; n];
    fill_log_walsh(&mut kernel, &tables.log);
    kernel
}

/// Copies the elements `pos..pos + size` of `data`.
pub fn copy_block(data: &[GfElement], pos: usize, size: usize) -> Vec<GfElement> {
    let mut block = Vec::new();
    let mut i = 0;
    while i < size {
        block.push(data[pos + i]);
        i += 1;
    }
    block
}

/// The elementwise XOR of `a` and `b`, which must be as long as `a`.
pub fn xor_elements_high(a: &[GfElement], b: &[GfElement]) -> Vec<GfElement> {
    let mut sum = Vec::new();
    let mut i = 0;
    while i < a.len() {
        sum.push(a[i] ^ b[i]);
        i += 1;
    }
    sum
}

/// Puts the received shards of a high-rate codeword where `DecoderWork` puts them: recovery
/// element `i` at position `i` and original `j` at position `chunk_size + j`, for the positions
/// that `received` marks. Every other element of `shards` stays as it is.
pub fn place_received_high(
    mut shards: Vec<GfElement>,
    originals: &[GfElement],
    recovery: &[GfElement],
    received: &Flags,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
) -> Vec<GfElement> {
    let end = chunk_size + original_count;
    let mut i = 0;
    while i < end {
        if received.received(i) {
            if i < recovery_count {
                let value = recovery[i];
                shards[i] = value;
            } else if i >= chunk_size {
                let value = originals[i - chunk_size];
                shards[i] = value;
            }
        }
        i += 1;
    }
    shards
}

/// The elementwise XOR of `a` and `b`, which must be as long as `a`.
pub fn xor_elements_low(a: &[GfElement], b: &[GfElement]) -> Vec<GfElement> {
    let mut sum = Vec::new();
    let mut i = 0;
    while i < a.len() {
        sum.push(a[i] ^ b[i]);
        i += 1;
    }
    sum
}

/// Puts the received shards of a low-rate codeword where `DecoderWork` puts them: original
/// `j` at position `j` and recovery element `i` at position `chunk_size + i`, for the positions
/// that `received` marks. Every other element of `shards` stays as it is.
pub fn place_received_low(
    mut shards: Vec<GfElement>,
    originals: &[GfElement],
    recovery: &[GfElement],
    received: &Flags,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
) -> Vec<GfElement> {
    let end = chunk_size + recovery_count;
    let mut i = 0;
    while i < end {
        if received.received(i) {
            if i < original_count {
                let value = originals[i];
                shards[i] = value;
            } else if i >= chunk_size {
                let value = recovery[i - chunk_size];
                shards[i] = value;
            }
        }
        i += 1;
    }
    shards
}

/// The logarithms of the low-rate erasure locator at the positions below the domain end
/// `chunk_size + recovery_count`, by the path that `rate_low::with_erasures` takes for that end:
/// `locator_direct` up to `DIRECT_EVALUATION_LIMIT`, and above it `locator_low` on the kernel
/// production generates for `size` positions. The second path leaves `size` entries, of which
/// the decoder reads those below the end.
pub fn erasures_low(
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    size: usize,
    received: &Flags,
    tables: &Tables,
) -> Vec<GfElement> {
    let end = chunk_size + recovery_count;
    if end <= DIRECT_EVALUATION_LIMIT {
        let mut erasures = vec![0; end];
        locator_direct(&mut erasures, original_count, received, &tables.log);
        erasures
    } else {
        let kernel = log_walsh(size, tables);
        let mut erasures = vec![0; size];
        locator_low(
            &mut erasures,
            original_count,
            recovery_count,
            received,
            &kernel,
        );
        erasures
    }
}
