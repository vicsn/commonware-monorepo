//! Runs every claim on production's functions.

use super::{
    claims,
    model::{elements::Elements, reference::novel_basis_eval},
};
use crate::reed_solomon::engine::{
    self, Engine, GF_BITS, GF_MODULUS, GF_ORDER, GfElement, Naive, SHARD_CHUNK_BYTES, Scalar,
    ShardsRefMut, fwht,
    tables::{get_exp_log, get_log_walsh, get_short_log_walsh, get_skew},
    transform::{fft, fft_radix2, formal_derivative, ifft, ifft_radix2},
    utils::eval_poly_short,
};
use commonware_invariants::minifuzz;
use commonware_utils::test_rng;
use rand::{Rng as _, RngExt as _};

/// Values at the edges of the field and of the tables.
const EDGES: [GfElement; 10] = [
    0,
    1,
    2,
    3,
    15,
    16,
    0x00FF,
    0x8000,
    GF_MODULUS - 1,
    GF_MODULUS,
];

/// Calls `check` on the edges and on random values.
fn each_value(mut check: impl FnMut(GfElement)) {
    let mut rng = test_rng();
    for value in EDGES {
        check(value);
    }
    for _ in 0..16 {
        check(rng.random());
    }
}

#[test]
fn cantor_basis_is_a_basis() {
    each_value(|a| {
        each_value(|b| {
            assert!(claims::cantor_basis_is_linear(a, b));
            assert!(claims::cantor_basis_is_independent(a, b));
        });
    });
}

#[test]
fn cantor_basis_is_cantor() {
    for i in 0..=17 {
        assert!(claims::cantor_basis_is_cantor(i));
    }
    assert!(claims::cantor_basis_is_cantor(usize::MAX));
}

#[test]
fn tables_are_inverse_and_list_powers() {
    each_value(|a| {
        assert!(claims::exp_is_power_of_x(a));
        assert!(claims::log_inverts_exp(a));
        assert!(claims::exp_inverts_log(a));
        assert!(claims::nonzero_has_inverse(a));
    });
}

#[test]
fn mul_is_field_multiplication() {
    each_value(|a| {
        each_value(|log_m| {
            assert!(claims::mul_is_polynomial_mul(a, log_m));
            assert!(claims::mul16_is_mul(a, log_m));
            assert!(claims::add_mod_and_sub_mod_are_modular(a, log_m));
        });
    });
}

#[test]
fn mul_is_linear_and_composes() {
    let mut rng = test_rng();
    each_value(|a| {
        each_value(|log_m| {
            for b in [0, a, GF_MODULUS, rng.random()] {
                assert!(claims::mul_distributes_over_xor(a, b, log_m));
                assert!(claims::mul_adds_logarithms(a, log_m, b));
            }
        });
    });
}

#[test]
fn chunk_operations_are_elementwise() {
    let mut rng = test_rng();
    for log_m in [0, 1, 0x8000, GF_MODULUS - 1, GF_MODULUS, rng.random()] {
        let mut x = [0; SHARD_CHUNK_BYTES];
        let mut y = [0; SHARD_CHUNK_BYTES];
        rng.fill_bytes(&mut x);
        rng.fill_bytes(&mut y);
        for i in [0, 1, 15, 31, 32, usize::MAX] {
            assert!(claims::chunk_mul_is_elementwise(x, log_m, i));
            assert!(claims::chunk_mul_add_is_elementwise(x, y, log_m, i));
        }
    }
}

/// The public `Scalar` engine multiplies each chunk as the claims' `mul16_chunk` does.
#[test]
fn scalar_engine_uses_the_proved_chunk_multiplication() {
    let mut rng = test_rng();
    let tables = super::harness::tables();
    for log_m in [0, 1, 0x8000, GF_MODULUS, rng.random()] {
        let mut chunks = [[0; SHARD_CHUNK_BYTES]; 3];
        for chunk in &mut chunks {
            rng.fill_bytes(chunk);
        }
        let mut expected = chunks;
        let lut = super::harness::mul16_entry(log_m, &tables);
        for chunk in &mut expected {
            crate::reed_solomon::engine::field::mul16_chunk(&lut, chunk);
        }
        Scalar::new().mul(&mut chunks, log_m);
        assert_eq!(chunks, expected);
    }
}

/// Every entry of the lazily initialized skew table is what `skew_holds_shifted_offsets` proves
/// of the generator: the butterfly coefficient of layer `m` for a block at offset `j`, a multiple
/// of `2^(m + 1)`, is the element `j >> m`. By `subspace_polynomial_is_shift` that is the value at
/// the point `j` of the polynomial vanishing on the span of the first `m` basis elements, which
/// the additive FFT calls for.
#[test]
fn skew_table_holds_shifted_offsets() {
    let log = &get_exp_log().log;
    let skew = get_skew();
    let mut checked = 0;
    for m in 0..GF_BITS {
        for j in (0..GF_ORDER - (1 << m)).step_by(1 << (m + 1)) {
            assert_eq!(skew[j + (1 << m) - 1], log[j >> m], "m={m} j={j}");
            checked += 1;
        }
    }
    assert_eq!(checked, skew.len());
}

#[test]
fn subspace_polynomial_is_shift() {
    for m in [0, 1, 2, 7, 10, GF_BITS, usize::MAX] {
        each_value(|x| assert!(claims::subspace_polynomial_is_shift(m, x)));
    }
    for x in [0, 1, 0x8000, GF_MODULUS] {
        assert!(claims::subspace_polynomial_is_shift(GF_BITS - 1, x));
    }
}

#[test]
fn skew_holds_shifted_offsets() {
    for m in [0, 1, 7, GF_BITS - 2, GF_BITS - 1, GF_BITS, usize::MAX] {
        for j in [0, 1, 2, 256, 0x8000, GF_ORDER - 2, GF_ORDER, usize::MAX] {
            assert!(claims::skew_holds_shifted_offsets(m, j));
        }
    }
}

/// The kernels behind production's statics are the ones the claims generate.
#[test]
fn walsh_kernels_are_generated() {
    let tables = super::harness::tables();
    assert_eq!(
        super::harness::log_walsh(GF_ORDER, &tables),
        get_log_walsh()
    );
    for level in 0..GF_BITS {
        let n = 1 << level;
        assert_eq!(
            super::harness::log_walsh(n, &tables),
            get_short_log_walsh(n)
        );
    }
}

#[test]
fn locator_is_computed_through_logarithms() {
    let mut rng = test_rng();
    for n in [0, 1, 2, 3, 4, 8, 64, 100, 1024, GF_ORDER, 2 * GF_ORDER] {
        for truncated_size in [0, 1, n / 2, n.saturating_sub(1), n, n + 1] {
            let erased: Vec<bool> = (0..n).map(|_| rng.random()).collect();
            for i in [0, 1, n / 3, n.saturating_sub(1), n] {
                assert!(claims::convolve_sums_logarithms(
                    erased.clone(),
                    truncated_size,
                    i
                ));
                each_value(|a| {
                    if n <= 64 || a <= 1 {
                        assert!(claims::locator_multiplies(
                            erased.clone(),
                            truncated_size,
                            i,
                            a
                        ));
                    }
                });
            }
        }
    }
    // Nothing erased, and everything erased.
    for n in [1, 16, 256] {
        for erased in [vec![false; n], vec![true; n]] {
            for i in 0..n.min(16) {
                assert!(claims::convolve_sums_logarithms(erased.clone(), n, i));
                assert!(claims::locator_multiplies(erased.clone(), n, i, 0x1234));
            }
        }
    }
}

/// Runs the transform claims on sizes up to 64, with every kind of truncation, at aligned
/// offsets up to the end of the skew table, and on inputs outside the preconditions.
#[test]
fn transforms_evaluate_and_interpolate() {
    let mut rng = test_rng();
    for size_log2 in 0..=6 {
        let size = 1usize << size_log2;
        for skew_delta in [0, size, 3 * size, GF_ORDER - size] {
            for truncated_size in [0, 1, size / 2, size - 1, size] {
                let pos = rng.random_range(0..3);
                let mut data: Vec<GfElement> = (0..pos + size + 2).map(|_| rng.random()).collect();

                // The same comparison on production's tables, so that the claim's guard
                // cannot hide it.
                let (skew, tables) = (get_skew(), get_exp_log());
                let (exp, log) = (&tables.exp, &tables.log);
                let mut shards = Elements {
                    data: data.clone(),
                    exp,
                    log,
                };
                fft(&mut shards, skew, pos, size, truncated_size, skew_delta);
                for t in 0..truncated_size {
                    let x = (skew_delta + t) as GfElement;
                    let value = novel_basis_eval(&data[pos..pos + size], x, exp, log);
                    assert_eq!(shards.data[pos + t], value);
                }

                for t in [0, size / 2, size - 1] {
                    assert!(claims::fft_evaluates_novel_basis(
                        data.clone(),
                        pos,
                        size,
                        truncated_size,
                        skew_delta,
                        t
                    ));
                }
                data[pos + truncated_size..pos + size].fill(0);
                for t in [0, size / 2, size - 1] {
                    assert!(claims::ifft_interpolates_novel_basis(
                        data.clone(),
                        pos,
                        size,
                        truncated_size,
                        skew_delta,
                        t
                    ));
                }
            }
        }
    }

    // Outside the preconditions the claims hold without running a transform: a size that is
    // not a power of two, a block past the end, an offset that is not aligned and an offset
    // past the skew table.
    for (len, pos, size, skew_delta) in [
        (3, 0, 3, 0),
        (3, 2, 2, 0),
        (3, usize::MAX, 2, 0),
        (2, 0, 2, 1),
        (2, 0, 2, GF_ORDER),
    ] {
        let data = vec![1; len];
        assert!(claims::fft_evaluates_novel_basis(
            data.clone(),
            pos,
            size,
            size,
            skew_delta,
            0
        ));
        assert!(claims::ifft_interpolates_novel_basis(
            data, pos, size, size, skew_delta, 0
        ));
    }
}

/// Runs every claim on inputs the fuzzer chooses.
#[test]
fn claims_hold_minifuzz() {
    minifuzz::test(|u| {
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
        let coefficients = (0..u.int_in_range(0..=70)?)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let k = u.int_in_range(0..=coefficients.len())?;
        // The locator claims cost two transforms of `erased.len()` entries.
        let erased = (0..1usize << u.int_in_range(0..=6)?)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<bool>, _>>()?;
        let truncated_size = u.int_in_range(0..=erased.len())?;
        let position = u.int_in_range(0..=erased.len())?;
        assert!(claims::cantor_basis_is_linear(a, b));
        assert!(claims::cantor_basis_is_independent(a, b));
        assert!(claims::cantor_basis_is_cantor(i));
        assert!(claims::exp_is_power_of_x(a));
        assert!(claims::log_inverts_exp(a));
        assert!(claims::exp_inverts_log(a));
        assert!(claims::mul_is_polynomial_mul(a, log_m));
        assert!(claims::nonzero_has_inverse(a));
        assert!(claims::mul_distributes_over_xor(a, b, log_m));
        assert!(claims::mul_adds_logarithms(a, log_m, b));
        assert!(claims::add_mod_and_sub_mod_are_modular(a, b));
        assert!(claims::mul16_is_mul(a, log_m));
        assert!(claims::chunk_mul_is_elementwise(x, log_m, i));
        assert!(claims::chunk_mul_add_is_elementwise(x, y, log_m, i));
        assert!(claims::subspace_polynomial_is_shift(small_m, a));
        assert!(claims::skew_holds_shifted_offsets(m, j));
        assert!(claims::convolve_sums_logarithms(
            erased.clone(),
            truncated_size,
            position
        ));
        assert!(claims::locator_multiplies(
            erased,
            truncated_size,
            position,
            a
        ));
        assert!(claims::formal_derivative_is_coefficientwise(
            coefficients,
            k
        ));
        // The transform claims cost a transform of `size` shards.
        let size = 1usize << u.int_in_range(0..=5)?;
        let pos = u.int_in_range(0..=3)?;
        let len = pos + size + u.int_in_range(0..=2)?;
        let shards = (0..len)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let transform_truncated = u.int_in_range(0..=size)?;
        let skew_delta = u.int_in_range(0..=GF_ORDER / size - 1)? * size;
        let t = u.int_in_range(0..=size)?;
        let mut zero_suffix = shards.clone();
        zero_suffix[pos + transform_truncated..pos + size].fill(0);
        assert!(claims::fft_evaluates_novel_basis(
            shards,
            pos,
            size,
            transform_truncated,
            skew_delta,
            t
        ));
        assert!(claims::ifft_interpolates_novel_basis(
            zero_suffix,
            pos,
            size,
            transform_truncated,
            skew_delta,
            t
        ));
        // The high-rate claims cost a few transforms of up to 32 shards.
        let high_originals = u.int_in_range(0..=12)?;
        let high_recovery = u.int_in_range(0..=8)?;
        let (high_chunk_size, high_points) =
            high_rate_claims::layout(high_originals, high_recovery);
        let high_work = (0..high_originals.next_multiple_of(high_chunk_size))
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let high_other = (0..high_work.len())
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let high_received = (0..high_points)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<bool>, _>>()?;
        let high_shards = (0..high_points)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let high_coefficients = if high_originals > 0 && high_recovery > 0 {
            high_rate_claims::coefficients_of(&high_work, high_originals, high_recovery)
        } else {
            Vec::new()
        };
        let high_position = u.int_in_range(0..=high_points)?;
        assert!(claims::encode_high_evaluates_codeword_polynomial(
            high_work.clone(),
            high_originals,
            high_recovery,
            high_chunk_size,
            high_points,
            high_coefficients,
            high_position,
        ));
        assert!(claims::encode_high_is_linear(
            high_work.clone(),
            high_other,
            high_originals,
            high_recovery,
            high_chunk_size,
            high_position,
        ));
        assert!(claims::decode_high_restores_erasures(
            high_work,
            high_originals,
            high_recovery,
            high_chunk_size,
            high_points,
            high_received,
            high_shards,
            u.arbitrary()?,
            high_position,
        ));
        // The low-rate claims cost a few transforms of up to 64 shards. Domains above 32
        // positions take the Walsh path of the erasure locator, smaller ones the direct path.
        let low_originals = u.int_in_range(0..=12)?;
        let low_recovery = u.int_in_range(0..=24)?;
        let (low_chunk_size, low_points) = low_rate_claims::layout(low_originals, low_recovery);
        let low_work = (0..low_recovery.next_multiple_of(low_chunk_size))
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let low_other = (0..low_work.len())
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let low_received = (0..low_points)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<bool>, _>>()?;
        let low_shards = (0..low_points)
            .map(|_| u.arbitrary())
            .collect::<Result<Vec<GfElement>, _>>()?;
        let low_coefficients = if low_originals > 0 && low_recovery > 0 {
            low_rate_claims::coefficients_of(&low_work, low_originals)
        } else {
            Vec::new()
        };
        let low_position = u.int_in_range(0..=low_points)?;
        assert!(claims::encode_low_evaluates_codeword_polynomial(
            low_work.clone(),
            low_originals,
            low_recovery,
            low_chunk_size,
            low_coefficients,
            low_position,
        ));
        assert!(claims::encode_low_is_linear(
            low_work.clone(),
            low_other,
            low_originals,
            low_recovery,
            low_chunk_size,
            low_position,
        ));
        assert!(claims::decode_low_restores_erasures(
            low_work,
            low_originals,
            low_recovery,
            low_chunk_size,
            low_points,
            low_received,
            low_shards,
            u.arbitrary()?,
            low_position,
        ));
        Ok(())
    });
}

/// Element `k` of the chunks of every shard, as one element per shard.
fn elements_at(
    chunks: &[[u8; SHARD_CHUNK_BYTES]],
    shard_chunks: usize,
    k: usize,
) -> Vec<GfElement> {
    let (chunk, i) = (k / (SHARD_CHUNK_BYTES / 2), k % (SHARD_CHUNK_BYTES / 2));
    chunks
        .chunks(shard_chunks)
        .map(|shard| super::model::reference::element(&shard[chunk], i))
        .collect()
}

/// Runs `on_chunks` on shards of two random chunks and `on_elements` on each of their 64
/// elements per shard, and checks that every element of every shard agrees.
fn agree_elementwise(
    shard_count: usize,
    zero_from: usize,
    on_chunks: impl Fn(&mut ShardsRefMut<'_>),
    on_elements: impl Fn(&mut Elements<'_>),
) {
    const SHARD_CHUNKS: usize = 2;
    let mut rng = test_rng();
    let tables = get_exp_log();
    let mut chunks = vec![[0; SHARD_CHUNK_BYTES]; shard_count * SHARD_CHUNKS];
    for chunk in &mut chunks[..zero_from.min(shard_count) * SHARD_CHUNKS] {
        rng.fill_bytes(chunk);
    }
    let before = chunks.clone();
    on_chunks(&mut ShardsRefMut::new(
        shard_count,
        SHARD_CHUNKS,
        &mut chunks,
    ));
    for k in 0..SHARD_CHUNKS * SHARD_CHUNK_BYTES / 2 {
        let mut elements = Elements {
            data: elements_at(&before, SHARD_CHUNKS, k),
            exp: &tables.exp,
            log: &tables.log,
        };
        on_elements(&mut elements);
        assert_eq!(
            elements.data,
            elements_at(&chunks, SHARD_CHUNKS, k),
            "k={k}"
        );
    }
}

/// The schedules of `engine/transform.rs` do to one element per shard what the `Scalar` and
/// `Naive` engines do to every element of their chunks.
#[test]
fn transforms_agree_on_elements_and_chunks() {
    let skew = get_skew();
    let (scalar, naive) = (Scalar::new(), Naive::new());
    for size in [1, 2, 4, 8, 16, 32, 64] {
        for pos in [0, 1, 5] {
            for truncated_size in [0, 1, size / 2, size - 1, size] {
                for skew_delta in [0, size, pos + size, 3 * size, GF_ORDER - size] {
                    let end = pos + size;
                    let count = end + 2;
                    agree_elementwise(
                        count,
                        count,
                        |shards| scalar.fft(shards, pos, size, truncated_size, skew_delta),
                        |elements| fft(elements, skew, pos, size, truncated_size, skew_delta),
                    );
                    agree_elementwise(
                        count,
                        count,
                        |shards| naive.fft(shards, pos, size, truncated_size, skew_delta),
                        |elements| {
                            fft_radix2(elements, skew, pos, size, truncated_size, skew_delta)
                        },
                    );

                    // The inputs of an inverse transform at and after `truncated_size` are zero.
                    agree_elementwise(
                        end,
                        pos + truncated_size,
                        |shards| scalar.ifft(shards, pos, size, truncated_size, skew_delta),
                        |elements| ifft(elements, skew, pos, size, truncated_size, skew_delta),
                    );
                    agree_elementwise(
                        end,
                        pos + truncated_size,
                        |shards| naive.ifft(shards, pos, size, truncated_size, skew_delta),
                        |elements| {
                            ifft_radix2(elements, skew, pos, size, truncated_size, skew_delta)
                        },
                    );
                }
            }
        }
    }
}

/// The schedule of the formal derivative does to one element per shard what production does to
/// every element of its chunks, and both match the reference passes.
#[test]
fn formal_derivative_agrees_on_elements_and_chunks() {
    for count in 0..=70 {
        agree_elementwise(count, count, engine::formal_derivative, |elements| {
            let mut expected = elements.data.clone();
            for i in 1..count {
                let width = 1 << i.trailing_zeros();
                for j in 0..width.min(count - i) {
                    expected[i - width + j] ^= expected[i + j];
                }
            }
            formal_derivative(elements, 0);
            assert_eq!(elements.data, expected);
        });
    }
}

/// The formal derivative adds to every coefficient the coefficients above it at the clear bits
/// of its index, at every shard count around the blocks of four and at the largest.
#[test]
fn formal_derivative_is_coefficientwise() {
    let mut rng = test_rng();
    for count in (0..=70).chain([255, 256, 257, 1023, GF_ORDER]) {
        let data: Vec<GfElement> = (0..count).map(|_| rng.random()).collect();
        let step = (count / 64).max(1);
        for k in (0..count)
            .step_by(step)
            .chain([count.saturating_sub(1), count])
        {
            assert!(claims::formal_derivative_is_coefficientwise(
                data.clone(),
                k
            ));
        }
    }
    // More shards than the field has points, and an index past the end.
    assert!(claims::formal_derivative_is_coefficientwise(
        vec![0; GF_ORDER + 1],
        0
    ));
    assert!(claims::formal_derivative_is_coefficientwise(
        vec![1, 2, 3],
        usize::MAX
    ));
    // Four coefficients: the leaf of one block.
    let mut elements = Elements {
        data: vec![1, 2, 4, 8],
        exp: &get_exp_log().exp,
        log: &get_exp_log().log,
    };
    formal_derivative(&mut elements, 0);
    assert_eq!(elements.data, [1 ^ 2 ^ 4, 2 ^ 8, 4 ^ 8, 8]);
}

/// `fwht::convolve` is what the public `eval_poly` and `eval_poly_short` run, and it
/// XOR-convolves its input with the logarithm table modulo `GF_MODULUS`.
#[test]
fn convolve_is_eval_poly() {
    let mut rng = test_rng();
    let log = &get_exp_log().log;
    let modulus = u64::from(GF_MODULUS);
    for (n, truncated_size) in [
        (1, 1),
        (2, 1),
        (8, 8),
        (64, 40),
        (512, 512),
        (GF_ORDER, 300),
    ] {
        let mut input = vec![0; n];
        for value in &mut input[..truncated_size] {
            *value = rng.random();
        }

        let mut core = input.clone();
        let mut public = input.clone();
        if n == GF_ORDER {
            fwht::convolve(&mut core, truncated_size, get_log_walsh());
            Scalar::eval_poly((&mut public[..]).try_into().unwrap(), truncated_size);
        } else {
            fwht::convolve(&mut core, truncated_size, get_short_log_walsh(n));
            eval_poly_short(&mut public, truncated_size);
        }
        assert_eq!(core, public, "n={n}");

        for i in (0..n).step_by(n.div_ceil(64)) {
            let mut sum = 0;
            for (j, value) in input.iter().enumerate().take(truncated_size) {
                if j != i {
                    sum += u64::from(*value) * u64::from(log[i ^ j]);
                }
            }
            assert_eq!(u64::from(core[i]) % modulus, sum % modulus, "n={n} i={i}");
        }
    }
}

/// The rate schedules on one element per shard against the public encoders and decoders.
mod rate_schedules {
    use super::super::model::{
        elements::Elements,
        rate::{ElementWork, Flags, locator_high, locator_low},
    };
    use crate::reed_solomon::{
        decoder_result::RecoveryDecoderResult,
        engine::{
            DefaultEngine, Engine, GF_MODULUS, GF_ORDER, GfElement, Naive, SHARD_CHUNK_BYTES,
            Scalar,
            tables::{get_exp_log, get_log_walsh, get_short_log_walsh, get_skew},
        },
        rate::{
            HighRate, LowRate, Rate, RateDecoder as _, RateEncoder as _, rate_high::eval_erasures,
            rate_low::with_erasures, schedule,
        },
    };
    use commonware_utils::test_rng;
    use fixedbitset::FixedBitSet;
    use rand::{Rng, RngExt as _};

    /// The bytes of a shard that holds `elements`: chunks of low bytes followed by their high bytes,
    /// the last of which may be partial.
    fn shard_of(elements: &[GfElement]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for chunk in elements.chunks(SHARD_CHUNK_BYTES / 2) {
            bytes.extend(chunk.iter().map(|element| *element as u8));
            bytes.extend(chunk.iter().map(|element| (*element >> 8) as u8));
        }
        bytes
    }

    /// The elements of a shard, inverting [`shard_of`].
    fn elements_of(shard: &[u8]) -> Vec<GfElement> {
        let mut elements = Vec::new();
        for chunk in shard.chunks(SHARD_CHUNK_BYTES) {
            let (low, high) = chunk.split_at(chunk.len() / 2);
            for (low, high) in low.iter().zip(high) {
                elements.push(GfElement::from(*low) | (GfElement::from(*high) << 8));
            }
        }
        elements
    }

    /// A random subset of `0..n` with `count` members, in ascending order.
    fn random_subset(rng: &mut impl Rng, n: usize, count: usize) -> Vec<usize> {
        let mut indices: Vec<usize> = (0..n).collect();
        for i in 0..count {
            let j = rng.random_range(i..n);
            indices.swap(i, j);
        }
        indices.truncate(count);
        indices.sort_unstable();
        indices
    }

    /// Random shards of one element each with `known` written over them, as a work buffer.
    fn element_work<'a>(
        rng: &mut impl Rng,
        work_count: usize,
        known: impl Iterator<Item = (usize, GfElement)>,
    ) -> ElementWork<'a> {
        let tables = get_exp_log();
        let mut data: Vec<GfElement> = (0..work_count).map(|_| rng.random()).collect();
        for (position, element) in known {
            data[position] = element;
        }
        ElementWork {
            elements: Elements {
                data,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: get_skew(),
        }
    }

    /// Encodes and decodes random shards of `shard_elements` elements with the encoder and decoder
    /// of rate `R`, and checks that the schedules of `rate/schedule.rs` compute the same recovery
    /// shards and restore the same shards on each element of the shards on its own.
    ///
    /// Also checks that the model's erasure locators are production's.
    fn rate_agrees_with_schedules<R: Rate<E>, E: Engine>(
        high: bool,
        new_engine: fn() -> E,
        original_count: usize,
        recovery_count: usize,
        shard_elements: usize,
    ) {
        let mut rng = test_rng();
        let tables = get_exp_log();
        let shard_bytes = 2 * shard_elements;
        let originals: Vec<Vec<GfElement>> = (0..original_count)
            .map(|_| (0..shard_elements).map(|_| rng.random()).collect())
            .collect();

        // Encoding.
        let mut encoder = R::encoder(
            original_count,
            recovery_count,
            shard_bytes,
            new_engine(),
            None,
        )
        .unwrap();
        for original in &originals {
            encoder.add_original_shard(shard_of(original)).unwrap();
        }
        let encoded = encoder.encode().unwrap();
        let recovery: Vec<Vec<GfElement>> = (0..recovery_count)
            .map(|i| elements_of(encoded.recovery(i).unwrap()))
            .collect();
        let chunk_size = if high {
            recovery_count.next_power_of_two()
        } else {
            original_count.next_power_of_two()
        };
        let work_count = if high {
            original_count.next_multiple_of(chunk_size)
        } else {
            recovery_count.next_multiple_of(chunk_size)
        };
        for k in 0..shard_elements {
            let known = originals.iter().map(|original| original[k]).enumerate();
            let mut work = element_work(&mut rng, work_count, known);
            if high {
                schedule::encode_high(&mut work, original_count, recovery_count);
            } else {
                schedule::encode_low(&mut work, original_count, recovery_count);
            }
            for (i, shard) in recovery.iter().enumerate() {
                assert_eq!(work.elements.data[i], shard[k], "recovery {i} element {k}");
            }
        }

        // Decoding.
        let (original_base, recovery_base, end) = if high {
            (chunk_size, 0, chunk_size + original_count)
        } else {
            (0, chunk_size, chunk_size + recovery_count)
        };
        let work_count = end.next_power_of_two();
        let max_missing = original_count.min(recovery_count);
        for pattern in 0..6 {
            // Lose one original, as many as can be restored, or some number between. Receive just
            // enough recovery shards, all of them, or some number between.
            let missing = match pattern {
                0 => 1,
                1 => max_missing,
                _ => rng.random_range(1..=max_missing),
            };
            let received_recovery = match pattern {
                0 | 2 => missing,
                1 | 3 => recovery_count,
                _ => rng.random_range(missing..=recovery_count),
            };
            let original_indices =
                random_subset(&mut rng, original_count, original_count - missing);
            let recovery_indices = random_subset(&mut rng, recovery_count, received_recovery);
            let compute_recovery = pattern % 2 == 1 || pattern == 4;

            let mut decoder = R::decoder(
                original_count,
                recovery_count,
                shard_bytes,
                new_engine(),
                None,
            )
            .unwrap();
            let mut flags = Flags {
                data: vec![false; work_count],
            };
            let mut received = FixedBitSet::with_capacity(work_count);
            let mut known = Vec::new();
            for &i in &original_indices {
                decoder
                    .add_original_shard(i, shard_of(&originals[i]))
                    .unwrap();
                known.push((original_base + i, &originals[i]));
            }
            for &i in &recovery_indices {
                decoder
                    .add_recovery_shard(i, shard_of(&recovery[i]))
                    .unwrap();
                known.push((recovery_base + i, &recovery[i]));
            }
            for (position, _) in &known {
                flags.data[*position] = true;
                received.insert(*position);
            }

            // The restored shards by work position.
            let decoded = decoder.decode(compute_recovery).unwrap().unwrap();
            let mut restored = Vec::new();
            for (i, original) in originals.iter().enumerate() {
                if !flags.data[original_base + i] {
                    let shard = elements_of(decoded.original(i).unwrap());
                    assert_eq!(&shard, original, "original {i}");
                    restored.push((original_base + i, shard));
                }
            }
            if compute_recovery {
                let decoded = RecoveryDecoderResult::new(decoded);
                for (i, recovery) in recovery.iter().enumerate() {
                    if !flags.data[recovery_base + i] {
                        let shard = elements_of(decoded.recovery(i).unwrap());
                        assert_eq!(&shard, recovery, "recovery {i}");
                        restored.push((recovery_base + i, shard));
                    }
                }
            }

            // The erasure locators: the indicator convolved with the kernel for the domain.
            let mut erasures = vec![0; work_count];
            let kernel: &[GfElement] = if work_count == GF_ORDER {
                get_log_walsh()
            } else {
                get_short_log_walsh(work_count)
            };
            let expected = if high {
                locator_high(
                    &mut erasures,
                    original_count,
                    recovery_count,
                    &flags,
                    kernel,
                );
                let mut expected = vec![0; work_count];
                eval_erasures::<E>(&mut expected, original_count, recovery_count, &received);
                expected.truncate(end);
                expected
            } else {
                locator_low(
                    &mut erasures,
                    original_count,
                    recovery_count,
                    &flags,
                    kernel,
                );
                let expected =
                    with_erasures::<E, _>(original_count, recovery_count, &received, <[_]>::to_vec);
                if end <= schedule::DIRECT_EVALUATION_LIMIT {
                    let mut direct = vec![0; end];
                    schedule::locator_direct(&mut direct, original_count, &flags, &tables.log);
                    assert_eq!(direct, expected);
                }
                expected
            };
            for i in 0..end {
                assert_eq!(
                    erasures[i] % GF_MODULUS,
                    expected[i] % GF_MODULUS,
                    "locator {i}"
                );
            }

            for k in 0..shard_elements {
                let known = known.iter().map(|(position, shard)| (*position, shard[k]));
                let mut work = element_work(&mut rng, work_count, known);
                if high {
                    schedule::decode_high(
                        &mut work,
                        original_count,
                        recovery_count,
                        &erasures,
                        &flags,
                        compute_recovery,
                    );
                } else {
                    schedule::decode_low(
                        &mut work,
                        original_count,
                        recovery_count,
                        &erasures,
                        &flags,
                        compute_recovery,
                    );
                }
                for (position, shard) in &restored {
                    assert_eq!(
                        work.elements.data[*position], shard[k],
                        "position {position} element {k}"
                    );
                }
            }
        }
    }

    /// Runs [`rate_agrees_with_schedules`] for both rates with engine `E`.
    fn rates_agree_with_schedules<E: Engine>(
        new_engine: fn() -> E,
        original_count: usize,
        recovery_count: usize,
        shard_elements: usize,
    ) {
        rate_agrees_with_schedules::<HighRate<E>, E>(
            true,
            new_engine,
            original_count,
            recovery_count,
            shard_elements,
        );
        rate_agrees_with_schedules::<LowRate<E>, E>(
            false,
            new_engine,
            original_count,
            recovery_count,
            shard_elements,
        );
    }

    /// The schedules of `rate/schedule.rs` on one element per shard compute what the public
    /// encoders and decoders of both rates compute on every element of their shards, for every
    /// engine of this machine.
    #[test]
    fn rates_agree_on_elements_and_shards() {
        // One whole chunk and a partial one.
        const SHARD_ELEMENTS: usize = 35;
        for (original_count, recovery_count) in [
            (1, 1),
            (1, 2),
            (2, 1),
            (2, 2),
            (3, 2),
            (2, 3),
            (3, 3),
            (4, 4),
            // More than one chunk, with and without a partial last chunk.
            (5, 2),
            (2, 5),
            (7, 1),
            (1, 7),
            (8, 3),
            (3, 8),
            (9, 3),
            (3, 9),
            (13, 4),
            (4, 13),
            (16, 4),
            (4, 16),
            (17, 6),
            (6, 17),
            (5, 5),
            (16, 16),
            (20, 31),
            (31, 20),
            (33, 33),
            (64, 64),
            (100, 37),
            (37, 100),
        ] {
            rates_agree_with_schedules(
                DefaultEngine::new,
                original_count,
                recovery_count,
                SHARD_ELEMENTS,
            );
            rates_agree_with_schedules(Scalar::new, original_count, recovery_count, SHARD_ELEMENTS);
            rates_agree_with_schedules(Naive::new, original_count, recovery_count, SHARD_ELEMENTS);
        }
    }

    /// [`rates_agree_on_elements_and_shards`] on a decoding domain that spans the whole field, where
    /// production evaluates the erasure locator with `Engine::eval_poly`.
    #[test]
    fn rates_agree_on_the_whole_field() {
        rate_agrees_with_schedules::<HighRate<DefaultEngine>, _>(
            true,
            DefaultEngine::new,
            32768,
            3,
            1,
        );
        rate_agrees_with_schedules::<LowRate<DefaultEngine>, _>(
            false,
            DefaultEngine::new,
            3,
            32768,
            1,
        );
        rate_agrees_with_schedules::<HighRate<Scalar>, _>(true, Scalar::new, 40000, 2, 1);
        rate_agrees_with_schedules::<LowRate<Scalar>, _>(false, Scalar::new, 2, 40000, 1);
    }
}

/// The claims about the high-rate schedules.
mod high_rate_claims {
    use super::super::{
        claims,
        model::{
            elements::Elements,
            rate::ElementWork,
            reference::{
                high_chunk, high_encoder_work_count, high_size, is_codeword_polynomial_high,
            },
        },
    };
    use crate::reed_solomon::{
        engine::{
            GfElement, Scalar,
            tables::{get_exp_log, get_skew},
            transform::ifft,
        },
        rate::{HighRate, Rate, schedule::encode_high},
    };
    use commonware_utils::test_rng;
    use rand::{Rng, RngExt as _};

    /// The chunk size and the number of decoding points of the high-rate codec.
    pub fn layout(original_count: usize, recovery_count: usize) -> (usize, usize) {
        let chunk_size = recovery_count.next_power_of_two();
        (
            chunk_size,
            (chunk_size + original_count).next_power_of_two(),
        )
    }

    /// The coefficients in the novel basis of the polynomial through the high-rate codeword of
    /// the originals in `work` and through zero at the remaining points below the number of
    /// decoding points, by production's IFFT.
    pub fn coefficients_of(
        work: &[GfElement],
        original_count: usize,
        recovery_count: usize,
    ) -> Vec<GfElement> {
        let tables = get_exp_log();
        let (chunk_size, size) = layout(original_count, recovery_count);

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

    /// A random work buffer of the high-rate encoder.
    fn random_work(rng: &mut impl Rng, original_count: usize, chunk_size: usize) -> Vec<GfElement> {
        (0..original_count.next_multiple_of(chunk_size))
            .map(|_| rng.random())
            .collect()
    }

    #[test]
    fn layout_is_production_layout() {
        for original_count in 0..40 {
            for recovery_count in 0..40 {
                let (chunk_size, size) = layout(original_count, recovery_count);
                let supported = HighRate::<Scalar>::supports(original_count, recovery_count);
                assert_eq!(
                    high_chunk(original_count, recovery_count, chunk_size),
                    supported
                );
                if supported {
                    assert!(high_size(original_count, chunk_size, size));
                    assert!(!high_size(original_count, chunk_size, size * 2));
                    assert!(!high_chunk(original_count, recovery_count, chunk_size * 2));
                    assert_eq!(
                        high_encoder_work_count(original_count, chunk_size),
                        original_count.next_multiple_of(chunk_size)
                    );
                }
            }
        }
        for (original_count, recovery_count) in [
            (1, 65535),
            (32768, 32768),
            (32769, 32768),
            (65535, 1),
            (65535, 2),
            (65536, 1),
        ] {
            assert_eq!(
                high_chunk(
                    original_count,
                    recovery_count,
                    recovery_count.next_power_of_two()
                ),
                HighRate::<Scalar>::supports(original_count, recovery_count)
            );
        }
    }

    #[test]
    fn encoder_evaluates_the_codeword_polynomial_and_is_linear() {
        let mut rng = test_rng();
        let tables = get_exp_log();
        for (original_count, recovery_count) in [
            (1, 1),
            (1, 3),
            (2, 1),
            (3, 2),
            (4, 4),
            (5, 3),
            (7, 2),
            (8, 4),
            (9, 4),
            (13, 5),
            (6, 8),
        ] {
            let (chunk_size, size) = layout(original_count, recovery_count);
            let work = random_work(&mut rng, original_count, chunk_size);
            let other = random_work(&mut rng, original_count, chunk_size);
            let coefficients = coefficients_of(&work, original_count, recovery_count);
            assert!(is_codeword_polynomial_high(
                &coefficients,
                &work,
                original_count,
                chunk_size,
                size,
                &tables.exp,
                &tables.log,
            ));
            for i in 0..=recovery_count {
                assert!(claims::encode_high_evaluates_codeword_polynomial(
                    work.clone(),
                    original_count,
                    recovery_count,
                    chunk_size,
                    size,
                    coefficients.clone(),
                    i,
                ));
                assert!(claims::encode_high_is_linear(
                    work.clone(),
                    other.clone(),
                    original_count,
                    recovery_count,
                    chunk_size,
                    i,
                ));
            }
        }
    }

    #[test]
    fn decoder_restores_erasures() {
        let mut rng = test_rng();
        for (original_count, recovery_count) in [
            (1, 1),
            (1, 3),
            (2, 1),
            (3, 2),
            (4, 4),
            (5, 3),
            (7, 2),
            (9, 4),
            (6, 8),
        ] {
            let (chunk_size, size) = layout(original_count, recovery_count);
            let work = random_work(&mut rng, original_count, chunk_size);
            for round in 0..6 {
                // Exactly enough shards, then more, in random positions.
                let wanted = (original_count + round / 2).min(original_count + recovery_count);
                let mut received = vec![false; size];
                let mut count = 0;
                while count < wanted {
                    let shard = rng.random_range(0..original_count + recovery_count);
                    let position = if shard < recovery_count {
                        shard
                    } else {
                        chunk_size + shard - recovery_count
                    };
                    if !received[position] {
                        received[position] = true;
                        count += 1;
                    }
                }
                let shards: Vec<GfElement> = (0..size).map(|_| rng.random()).collect();
                for i in 0..=size {
                    assert!(claims::decode_high_restores_erasures(
                        work.clone(),
                        original_count,
                        recovery_count,
                        chunk_size,
                        size,
                        received.clone(),
                        shards.clone(),
                        round % 2 == 0,
                        i,
                    ));
                }
            }
        }
    }
}

/// The claims about the low-rate schedules.
mod low_rate_claims {
    use super::super::{
        claims,
        model::{
            elements::Elements,
            reference::{is_codeword_polynomial_low, low_chunk, low_encoder_work_count, low_size},
        },
    };
    use crate::reed_solomon::{
        engine::{
            GfElement, Scalar,
            tables::{get_exp_log, get_skew},
            transform::ifft,
        },
        rate::{LowRate, Rate, schedule::DIRECT_EVALUATION_LIMIT},
    };
    use commonware_utils::test_rng;
    use rand::{Rng, RngExt as _};

    /// The chunk size and the number of decoding points of the low-rate codec.
    pub fn layout(original_count: usize, recovery_count: usize) -> (usize, usize) {
        let chunk_size = original_count.next_power_of_two();
        (
            chunk_size,
            (chunk_size + recovery_count).next_power_of_two(),
        )
    }

    /// The coefficients in the novel basis of the polynomial through the originals in `work`
    /// and through zero at the remaining points below the chunk size, by production's IFFT.
    pub fn coefficients_of(work: &[GfElement], original_count: usize) -> Vec<GfElement> {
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

    /// A random work buffer of the low-rate encoder.
    fn random_work(rng: &mut impl Rng, recovery_count: usize, chunk_size: usize) -> Vec<GfElement> {
        (0..recovery_count.next_multiple_of(chunk_size))
            .map(|_| rng.random())
            .collect()
    }

    #[test]
    fn layout_is_production_layout() {
        for original_count in 0..40 {
            for recovery_count in 0..40 {
                let (chunk_size, size) = layout(original_count, recovery_count);
                let supported = LowRate::<Scalar>::supports(original_count, recovery_count);
                assert_eq!(
                    low_chunk(original_count, recovery_count, chunk_size),
                    supported
                );
                if supported {
                    assert!(low_size(recovery_count, chunk_size, size));
                    assert!(!low_size(recovery_count, chunk_size, size * 2));
                    assert!(!low_chunk(original_count, recovery_count, chunk_size * 2));
                    assert_eq!(
                        low_encoder_work_count(recovery_count, chunk_size),
                        recovery_count.next_multiple_of(chunk_size)
                    );
                }
            }
        }
        for (original_count, recovery_count) in [
            (65535, 1),
            (32768, 32768),
            (32768, 32769),
            (1, 65535),
            (2, 65535),
            (1, 65536),
        ] {
            assert_eq!(
                low_chunk(
                    original_count,
                    recovery_count,
                    original_count.next_power_of_two()
                ),
                LowRate::<Scalar>::supports(original_count, recovery_count)
            );
        }
    }

    #[test]
    fn encoder_evaluates_the_codeword_polynomial_and_is_linear() {
        let mut rng = test_rng();
        let tables = get_exp_log();
        for (original_count, recovery_count) in [
            (1, 1),
            (3, 1),
            (1, 2),
            (2, 3),
            (4, 4),
            (3, 5),
            (2, 7),
            (4, 8),
            (4, 9),
            (5, 13),
            (8, 6),
        ] {
            let (chunk_size, _) = layout(original_count, recovery_count);
            let work = random_work(&mut rng, recovery_count, chunk_size);
            let other = random_work(&mut rng, recovery_count, chunk_size);
            let coefficients = coefficients_of(&work, original_count);
            assert!(is_codeword_polynomial_low(
                &coefficients,
                &work,
                original_count,
                chunk_size,
                &tables.exp,
                &tables.log,
            ));
            for i in 0..=recovery_count {
                assert!(claims::encode_low_evaluates_codeword_polynomial(
                    work.clone(),
                    original_count,
                    recovery_count,
                    chunk_size,
                    coefficients.clone(),
                    i,
                ));
                assert!(claims::encode_low_is_linear(
                    work.clone(),
                    other.clone(),
                    original_count,
                    recovery_count,
                    chunk_size,
                    i,
                ));
            }
        }
    }

    #[test]
    fn decoder_restores_erasures() {
        let mut rng = test_rng();
        let mut walsh = 0;
        let mut direct = 0;
        for (original_count, recovery_count) in [
            (1, 1),
            (3, 1),
            (1, 2),
            (2, 3),
            (4, 4),
            (3, 5),
            (2, 7),
            (4, 9),
            (8, 6),
            // Domains that end at, just above and well above the limit of the direct locator.
            (8, 24),
            (8, 25),
            (5, 30),
            (20, 31),
            (33, 3),
        ] {
            let (chunk_size, size) = layout(original_count, recovery_count);
            if chunk_size + recovery_count <= DIRECT_EVALUATION_LIMIT {
                direct += 1;
            } else {
                walsh += 1;
            }
            let work = random_work(&mut rng, recovery_count, chunk_size);
            for round in 0..6 {
                // Exactly enough shards, then more, in random positions.
                let wanted = (original_count + round / 2).min(original_count + recovery_count);
                let mut received = vec![false; size];
                let mut count = 0;
                while count < wanted {
                    let shard = rng.random_range(0..original_count + recovery_count);
                    let position = if shard < original_count {
                        shard
                    } else {
                        chunk_size + shard - original_count
                    };
                    if !received[position] {
                        received[position] = true;
                        count += 1;
                    }
                }
                let shards: Vec<GfElement> = (0..size).map(|_| rng.random()).collect();
                for i in 0..=size {
                    assert!(claims::decode_low_restores_erasures(
                        work.clone(),
                        original_count,
                        recovery_count,
                        chunk_size,
                        size,
                        received.clone(),
                        shards.clone(),
                        round % 2 == 0,
                        i,
                    ));
                }
            }
        }
        assert!(walsh > 0 && direct > 0);
    }
}
