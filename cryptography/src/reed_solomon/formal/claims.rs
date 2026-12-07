//! The claims: each function returns `true` on every input.
//!
//! An element of the field is a `u16` of coordinates in the Cantor basis, and
//! [`cantor_to_polynomial`] gives the polynomial over GF(2) it stands for. Production multiplies
//! an element by the element with a given logarithm, so the claims quantify over logarithms:
//! every element but zero has one (`exp_inverts_log`).

use super::{
    super::{
        engine::{
            field::{
                GF_BITS, GF_MODULUS, GF_ORDER, GfElement, SHARD_CHUNK_BYTES, add_mod, mul, mul16,
                mul16_add_chunk, mul16_chunk, sub_mod,
            },
            fwht::convolve,
            transform::{fft, formal_derivative, ifft},
        },
        rate::schedule::{Received as _, decode_high, decode_low, encode_high, encode_low},
    },
    harness::{
        copy_block, erasures_low, log_walsh, mul16_entry, place_received_high, place_received_low,
        skew, tables, xor_elements_high, xor_elements_low,
    },
    model::{
        elements::Elements,
        rate::{ElementWork, Flags, locator_high},
        reference::{
            X, cantor_to_polynomial, derivative_coefficient, element, high_chunk,
            high_encoder_work_count, high_size, indicator, is_codeword_polynomial_high,
            is_codeword_polynomial_low, is_zero, locator_product, logarithm_sum, low_chunk,
            low_encoder_work_count, low_size, novel_basis_eval, polynomial_mul, product,
            received_count_high, received_count_low, subspace_polynomial, transform_fits,
        },
    },
};

/// (Safety.) The change of basis is linear: the polynomial of a XOR is the sum of the polynomials.
pub fn cantor_basis_is_linear(a: GfElement, b: GfElement) -> bool {
    cantor_to_polynomial(a ^ b) == cantor_to_polynomial(a) ^ cantor_to_polynomial(b)
}

/// (Safety.) The Cantor basis is a basis: different coordinates stand for different polynomials.
pub fn cantor_basis_is_independent(a: GfElement, b: GfElement) -> bool {
    a == b || cantor_to_polynomial(a) != cantor_to_polynomial(b)
}

/// (Safety.) The basis is a Cantor basis: its first element is one and every other element `b`
/// satisfies `b^2 + b = ` the element before it. In Cantor coordinates basis element `i` is `1 <<
/// i`.
pub fn cantor_basis_is_cantor(i: usize) -> bool {
    if i == 0 {
        cantor_to_polynomial(1) == 1
    } else if i >= GF_BITS {
        true
    } else {
        let tables = tables();
        let b: GfElement = 1 << i;
        let square = mul(b, tables.log[b as usize], &tables.exp, &tables.log);
        square ^ b == 1 << (i - 1)
    }
}

/// (Safety.) The exponentiation table lists the powers of `x`: entry zero is one and each entry is
/// the previous one times `x`, up to entry `GF_MODULUS`.
pub fn exp_is_power_of_x(e: GfElement) -> bool {
    let tables = tables();
    if e == 0 {
        cantor_to_polynomial(tables.exp[0]) == 1
    } else {
        let previous = cantor_to_polynomial(tables.exp[(e - 1) as usize]);
        cantor_to_polynomial(tables.exp[e as usize]) == polynomial_mul(previous, X)
    }
}

/// (Safety.) The logarithm table inverts the exponentiation table below `GF_MODULUS`, so the powers
/// `x^0, ..., x^(GF_MODULUS - 1)` are distinct, and entry `GF_MODULUS` is one again.
pub fn log_inverts_exp(e: GfElement) -> bool {
    let tables = tables();
    if e == GF_MODULUS {
        tables.exp[e as usize] == tables.exp[0]
    } else {
        tables.log[tables.exp[e as usize] as usize] == e
    }
}

/// (Safety.) The exponentiation table inverts the logarithm table: every element but zero is the
/// power of `x` that its logarithm, below `GF_MODULUS`, names. Zero maps to `GF_MODULUS`.
pub fn exp_inverts_log(a: GfElement) -> bool {
    let tables = tables();
    let log_a = tables.log[a as usize];
    if a == 0 {
        log_a == GF_MODULUS
    } else {
        log_a < GF_MODULUS && tables.exp[log_a as usize] == a
    }
}

/// (Safety.) Production's multiplication is multiplication of polynomials modulo `GF_POLYNOMIAL`:
/// for every element `a` and every logarithm `log_m`, the polynomial of `mul(a, log_m)` is the
/// product of the polynomial of `a` and the polynomial of the element with logarithm `log_m`.
pub fn mul_is_polynomial_mul(a: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let m = tables.exp[log_m as usize];
    let product = mul(a, log_m, &tables.exp, &tables.log);
    cantor_to_polynomial(product)
        == polynomial_mul(cantor_to_polynomial(a), cantor_to_polynomial(m))
}

/// (Safety.) Every element but zero has an inverse, so the polynomials modulo `GF_POLYNOMIAL` are a
/// field: the product of `a` and the element with logarithm `GF_MODULUS - log(a)` is one.
pub fn nonzero_has_inverse(a: GfElement) -> bool {
    let tables = tables();
    let log_inverse = GF_MODULUS - tables.log[a as usize];
    a == 0 || mul(a, log_inverse, &tables.exp, &tables.log) == tables.exp[0]
}

/// (Safety.) Multiplication distributes over addition, which is XOR.
pub fn mul_distributes_over_xor(a: GfElement, b: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let sum = mul(a ^ b, log_m, &tables.exp, &tables.log);
    sum == mul(a, log_m, &tables.exp, &tables.log) ^ mul(b, log_m, &tables.exp, &tables.log)
}

/// (Safety.) Multiplying by two logarithms in turn multiplies by their sum modulo `GF_MODULUS`.
pub fn mul_adds_logarithms(a: GfElement, log_m: GfElement, log_n: GfElement) -> bool {
    let tables = tables();
    let twice = mul(
        mul(a, log_m, &tables.exp, &tables.log),
        log_n,
        &tables.exp,
        &tables.log,
    );
    twice == mul(a, add_mod(log_m, log_n), &tables.exp, &tables.log)
}

/// (Safety.) `add_mod` adds and `sub_mod` subtracts modulo `GF_MODULUS`, with results that fit a
/// table index.
pub fn add_mod_and_sub_mod_are_modular(a: GfElement, b: GfElement) -> bool {
    let modulus = GF_MODULUS as u32;
    let sum = add_mod(a, b) as u32;
    let difference = sub_mod(a, b) as u32;
    sum % modulus == (a as u32 + b as u32) % modulus
        && (difference + b as u32) % modulus == a as u32 % modulus
}

/// (Safety.) The `Scalar` engine's four lookups, one per nibble of an element, multiply like `mul`.
pub fn mul16_is_mul(a: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let lut = mul16_entry(log_m, &tables);
    mul16(&lut, a as u8, (a >> 8) as u8) == mul(a, log_m, &tables.exp, &tables.log)
}

/// (Safety.) The `Scalar` engine multiplies a chunk element by element: element `i` of the product
/// is `mul` of element `i` of the chunk, whatever the other elements are.
pub fn chunk_mul_is_elementwise(
    chunk: [u8; SHARD_CHUNK_BYTES],
    log_m: GfElement,
    i: usize,
) -> bool {
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = tables();
        let lut = mul16_entry(log_m, &tables);
        let mut product = chunk;
        mul16_chunk(&lut, &mut product);
        element(&product, i) == mul(element(&chunk, i), log_m, &tables.exp, &tables.log)
    }
}

/// (Safety.) The `Scalar` engine's multiply-and-add works element by element: element `i` of the
/// result is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other elements are.
pub fn chunk_mul_add_is_elementwise(
    x: [u8; SHARD_CHUNK_BYTES],
    y: [u8; SHARD_CHUNK_BYTES],
    log_m: GfElement,
    i: usize,
) -> bool {
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = tables();
        let lut = mul16_entry(log_m, &tables);
        let mut sum = x;
        mul16_add_chunk(&lut, &mut sum, &y);
        let product = mul(element(&y, i), log_m, &tables.exp, &tables.log);
        element(&sum, i) == element(&x, i) ^ product
    }
}

/// (Safety.) The polynomial vanishing on the span of the first `m` basis elements is a shift of
/// Cantor coordinates: its value at `x` is `x >> m`. So it is linear over XOR, and its value at
/// basis element `m` is one.
pub fn subspace_polynomial_is_shift(m: usize, x: GfElement) -> bool {
    if m >= GF_BITS {
        true
    } else {
        let tables = tables();
        subspace_polynomial(m, x, &tables.exp, &tables.log) == x >> m
    }
}

/// (Safety.) The skew table holds the logarithms of the subspace polynomials at the offsets of the
/// transform's blocks: for `m < GF_BITS` and `j` a multiple of `2^(m + 1)`, entry `j + 2^m - 1` is
/// the logarithm of `j >> m`, which is `GF_MODULUS` for zero. These are all the entries.
pub fn skew_holds_shifted_offsets(m: usize, j: usize) -> bool {
    if m >= GF_BITS || j >= GF_ORDER {
        true
    } else {
        let width = 1usize << m;
        let index = j + width - 1;
        let remainder = j % (2 * width);
        if remainder != 0 || index >= GF_MODULUS as usize {
            true
        } else {
            let tables = tables();
            let skew = skew(&tables);
            skew[index] == tables.log[j >> m]
        }
    }
}

/// (Safety.) The Walsh transforms compute the logarithm of the erasure locator. Let the erased
/// positions be the `j < truncated_size` with `erased[j]`, among `n = erased.len()` positions, a
/// power of two up to `GF_ORDER`. On their indicator and the kernel production generates for `n`,
/// production's `convolve` leaves at every position `i` a number congruent modulo `GF_MODULUS` to
/// the sum of the logarithms of `i ^ j` over the erased `j` other than `i`.
pub fn convolve_sums_logarithms(erased: Vec<bool>, truncated_size: usize, i: usize) -> bool {
    let n = erased.len();
    if !n.is_power_of_two() || n > GF_ORDER || truncated_size > n || i >= n {
        true
    } else {
        let tables = tables();
        let kernel = log_walsh(n, &tables);
        let mut data = indicator(&erased, truncated_size);
        convolve(&mut data, truncated_size, &kernel);
        let modulus = GF_MODULUS as u64;
        data[i] as u64 % modulus == logarithm_sum(&erased, truncated_size, i, &tables.log) % modulus
    }
}

/// (Safety.) Multiplying through the number that `convolve` leaves at position `i` multiplies by
/// the product of `i ^ j` over the erased `j` other than `i`, and multiplying through `GF_MODULUS`
/// minus that number divides by it. The decoders pass both to the engine as logarithms, where `0`
/// and `GF_MODULUS` both name one. Same erased positions as `convolve_sums_logarithms`.
pub fn locator_multiplies(
    erased: Vec<bool>,
    truncated_size: usize,
    i: usize,
    a: GfElement,
) -> bool {
    let n = erased.len();
    if !n.is_power_of_two() || n > GF_ORDER || truncated_size > n || i >= n {
        true
    } else {
        let tables = tables();
        let kernel = log_walsh(n, &tables);
        let mut data = indicator(&erased, truncated_size);
        convolve(&mut data, truncated_size, &kernel);
        let log_locator = data[i];
        let locator = locator_product(&erased, truncated_size, i, &tables.exp, &tables.log);
        let scaled = mul(a, log_locator, &tables.exp, &tables.log);
        let restored = mul(scaled, GF_MODULUS - log_locator, &tables.exp, &tables.log);
        scaled == product(a, locator, &tables.exp, &tables.log) && restored == a
    }
}

/// (Safety.) The FFT evaluates: its input block holds the coefficients of a polynomial in the novel
/// basis, and output `t` below `truncated_size` is the value of that polynomial at the point
/// `skew_delta + t`. Stated for the schedule of the `Scalar` engine on one element per shard.
pub fn fft_evaluates_novel_basis(
    data: Vec<GfElement>,
    pos: usize,
    size: usize,
    truncated_size: usize,
    skew_delta: usize,
    t: usize,
) -> bool {
    if !transform_fits(data.len(), pos, size, truncated_size, skew_delta) || t >= truncated_size {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        let coefficients = copy_block(&data, pos, size);
        let mut shards = Elements {
            data,
            exp: &tables.exp,
            log: &tables.log,
        };
        fft(&mut shards, &skew, pos, size, truncated_size, skew_delta);
        let x = (skew_delta + t) as GfElement;
        shards.data[pos + t] == novel_basis_eval(&coefficients, x, &tables.exp, &tables.log)
    }
}

/// (Safety.) The IFFT interpolates: if the inputs from `truncated_size` on are zero, its output
/// block holds the coefficients of a polynomial in the novel basis whose value at the point
/// `skew_delta + t` is input `t`, for every `t` of the block. Stated for the schedule of the
/// `Scalar` engine on one element per shard.
pub fn ifft_interpolates_novel_basis(
    data: Vec<GfElement>,
    pos: usize,
    size: usize,
    truncated_size: usize,
    skew_delta: usize,
    t: usize,
) -> bool {
    let fits = transform_fits(data.len(), pos, size, truncated_size, skew_delta) && t < size;
    if !fits || !is_zero(&data, pos + truncated_size, pos + size) {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        let value = data[pos + t];
        let mut shards = Elements {
            data,
            exp: &tables.exp,
            log: &tables.log,
        };
        ifft(&mut shards, &skew, pos, size, truncated_size, skew_delta);
        let coefficients = copy_block(&shards.data, pos, size);
        let x = (skew_delta + t) as GfElement;
        novel_basis_eval(&coefficients, x, &tables.exp, &tables.log) == value
    }
}

/// (Safety.) The formal derivative schedule works coefficient by coefficient: on `data.len()`
/// shards of one element each, up to `GF_ORDER`, production's `formal_derivative` leaves in shard
/// `k` the element `k` of `data` plus the elements `k + 2^b` over the clear bits `b` of `k`
/// with `k + 2^b` below `data.len()`. These are the coefficients of the polynomial plus its derivative,
/// which is the derivative wherever the polynomial vanishes.
pub fn formal_derivative_is_coefficientwise(data: Vec<GfElement>, k: usize) -> bool {
    if data.len() > GF_ORDER || k >= data.len() {
        true
    } else {
        let tables = tables();
        let expected = derivative_coefficient(&data, k);
        let mut elements = Elements {
            data,
            exp: &tables.exp,
            log: &tables.log,
        };
        formal_derivative(&mut elements, 0);
        elements.data[k] == expected
    }
}

/// (Safety.) The high-rate encoder evaluates the codeword polynomial. `work` is the encoder's work
/// buffer: the originals at `0..original_count`, then anything up to a multiple of `chunk_size`.
/// For every polynomial of degree below `size - chunk_size`, given by its `coefficients` in the
/// novel basis, whose value at the point `chunk_size + j` is original `j` and which is zero at the
/// points from `chunk_size + original_count` up to `size`: production's `encode_high` leaves in
/// shard `i` below `recovery_count` the value of that polynomial at the point `i`. Stated on one
/// element per shard.
pub fn encode_high_evaluates_codeword_polynomial(
    work: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    size: usize,
    coefficients: Vec<GfElement>,
    i: usize,
) -> bool {
    let fits = high_chunk(original_count, recovery_count, chunk_size)
        && high_size(original_count, chunk_size, size)
        && work.len() == high_encoder_work_count(original_count, chunk_size)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        if !is_codeword_polynomial_high(
            &coefficients,
            &work,
            original_count,
            chunk_size,
            size,
            &tables.exp,
            &tables.log,
        ) {
            true
        } else {
            let mut work = ElementWork {
                elements: Elements {
                    data: work,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_high(&mut work, original_count, recovery_count);
            let x = i as GfElement;
            work.elements.data[i] == novel_basis_eval(&coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// (Safety.) The high-rate encoder is linear: recovery element `i` of the XOR of two work buffers
/// is the XOR of their recovery elements `i`. Each buffer holds its originals at
/// `0..original_count`, then anything up to a multiple of `chunk_size`.
pub fn encode_high_is_linear(
    a: Vec<GfElement>,
    b: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    i: usize,
) -> bool {
    let fits = high_chunk(original_count, recovery_count, chunk_size)
        && a.len() == high_encoder_work_count(original_count, chunk_size)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        let sum = xor_elements_high(&a, &b);
        let mut work_a = ElementWork {
            elements: Elements {
                data: a,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_high(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork {
            elements: Elements {
                data: b,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_high(&mut work_b, original_count, recovery_count);
        let mut work_sum = ElementWork {
            elements: Elements {
                data: sum,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_high(&mut work_sum, original_count, recovery_count);
        work_sum.elements.data[i] == work_a.elements.data[i] ^ work_b.elements.data[i]
    }
}

/// (Safety.) The high-rate decoder restores every erased shard from any `original_count` shards of
/// a codeword.
///
/// `work` is the encoder's work buffer as in `encode_high_evaluates_codeword_polynomial`, and
/// the codeword is its originals with the recovery elements that production's `encode_high`
/// computes. `received` marks the positions of the decoder's work buffer that hold a shard:
/// recovery element `i` goes to position `i` and original `j` to position `chunk_size + j`.
/// `shards` is the decoder's work buffer before the received shards are put in, so every other
/// position holds anything. If at least `original_count` shards are received, then after the
/// erasure locator that the decoder computes (`locator_high`, on the kernel production
/// generates for `size` positions) and production's `decode_high`, every position of a missing
/// original holds that original, and with `compute_recovery` every position of a missing
/// recovery shard holds that recovery element. Stated on one element per shard, for position
/// `i`.
#[allow(
    clippy::too_many_arguments,
    reason = "The claim quantifies over each argument."
)]
pub fn decode_high_restores_erasures(
    work: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    size: usize,
    received: Vec<bool>,
    shards: Vec<GfElement>,
    compute_recovery: bool,
    i: usize,
) -> bool {
    let fits = high_chunk(original_count, recovery_count, chunk_size)
        && high_size(original_count, chunk_size, size)
        && work.len() == high_encoder_work_count(original_count, chunk_size)
        && shards.len() == size;
    if !fits {
        true
    } else {
        let received = Flags { data: received };
        let count = received_count_high(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = tables();
            let skew = skew(&tables);

            // The codeword.
            let originals = copy_block(&work, 0, original_count);
            let mut encoder = ElementWork {
                elements: Elements {
                    data: work,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_high(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_high(
                shards,
                &originals,
                &encoder.elements.data,
                &received,
                original_count,
                recovery_count,
                chunk_size,
            );
            let kernel = log_walsh(size, &tables);
            let mut erasures = vec![0; size];
            locator_high(
                &mut erasures,
                original_count,
                recovery_count,
                &received,
                &kernel,
            );

            let mut decoder = ElementWork {
                elements: Elements {
                    data: shards,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            decode_high(
                &mut decoder,
                original_count,
                recovery_count,
                &erasures,
                &received,
                compute_recovery,
            );
            if i < recovery_count {
                !compute_recovery || decoder.elements.data[i] == encoder.elements.data[i]
            } else if i < chunk_size || i >= chunk_size + original_count {
                true
            } else {
                decoder.elements.data[i] == originals[i - chunk_size]
            }
        }
    }
}

/// (Safety.) The low-rate encoder evaluates the codeword polynomial. `work` is the encoder's work
/// buffer: the originals at `0..original_count`, then anything up to a multiple of `chunk_size`.
/// For every polynomial of degree below `chunk_size`, given by its `coefficients` in the novel
/// basis, whose value at the point `j` is original `j` and which is zero at the points from
/// `original_count` up to `chunk_size`: production's `encode_low` leaves in shard `i` below
/// `recovery_count` the value of that polynomial at the point `chunk_size + i`. Stated on one
/// element per shard.
pub fn encode_low_evaluates_codeword_polynomial(
    work: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    coefficients: Vec<GfElement>,
    i: usize,
) -> bool {
    let fits = low_chunk(original_count, recovery_count, chunk_size)
        && work.len() == low_encoder_work_count(recovery_count, chunk_size)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        if !is_codeword_polynomial_low(
            &coefficients,
            &work,
            original_count,
            chunk_size,
            &tables.exp,
            &tables.log,
        ) {
            true
        } else {
            let mut work = ElementWork {
                elements: Elements {
                    data: work,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_low(&mut work, original_count, recovery_count);
            let x = (chunk_size + i) as GfElement;
            work.elements.data[i] == novel_basis_eval(&coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// (Safety.) The low-rate encoder is linear: recovery element `i` of the XOR of two work buffers is
/// the XOR of their recovery elements `i`. Each buffer holds its originals at `0..original_count`,
/// then anything up to a multiple of `chunk_size`.
pub fn encode_low_is_linear(
    a: Vec<GfElement>,
    b: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    i: usize,
) -> bool {
    let fits = low_chunk(original_count, recovery_count, chunk_size)
        && a.len() == low_encoder_work_count(recovery_count, chunk_size)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = tables();
        let skew = skew(&tables);
        let sum = xor_elements_low(&a, &b);
        let mut work_a = ElementWork {
            elements: Elements {
                data: a,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_low(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork {
            elements: Elements {
                data: b,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_low(&mut work_b, original_count, recovery_count);
        let mut work_sum = ElementWork {
            elements: Elements {
                data: sum,
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_low(&mut work_sum, original_count, recovery_count);
        work_sum.elements.data[i] == work_a.elements.data[i] ^ work_b.elements.data[i]
    }
}

/// (Safety.) The low-rate decoder restores every erased shard from any `original_count` shards of a
/// codeword.
///
/// `work` is the encoder's work buffer as in `encode_low_evaluates_codeword_polynomial`, and
/// the codeword is its originals with the recovery elements that production's `encode_low`
/// computes. `received` marks the positions of the decoder's work buffer that hold a shard:
/// original `j` goes to position `j` and recovery element `i` to position `chunk_size + i`.
/// `shards` is the decoder's work buffer before the received shards are put in, so every other
/// position holds anything. If at least `original_count` shards are received, then after the
/// erasure locator that the decoder computes (`erasures_low`: `locator_direct` for a domain of
/// at most `DIRECT_EVALUATION_LIMIT` positions, else `locator_low` on the kernel production
/// generates for `size` positions) and production's `decode_low`, every position of a missing
/// original holds that original, and with `compute_recovery` every position of a missing
/// recovery shard holds that recovery element. Stated on one element per shard, for position
/// `i`.
#[allow(
    clippy::too_many_arguments,
    reason = "The claim quantifies over each argument."
)]
pub fn decode_low_restores_erasures(
    work: Vec<GfElement>,
    original_count: usize,
    recovery_count: usize,
    chunk_size: usize,
    size: usize,
    received: Vec<bool>,
    shards: Vec<GfElement>,
    compute_recovery: bool,
    i: usize,
) -> bool {
    let fits = low_chunk(original_count, recovery_count, chunk_size)
        && low_size(recovery_count, chunk_size, size)
        && work.len() == low_encoder_work_count(recovery_count, chunk_size)
        && shards.len() == size;
    if !fits {
        true
    } else {
        let received = Flags { data: received };
        let count = received_count_low(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = tables();
            let skew = skew(&tables);

            // The codeword.
            let originals = copy_block(&work, 0, original_count);
            let mut encoder = ElementWork {
                elements: Elements {
                    data: work,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_low(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_low(
                shards,
                &originals,
                &encoder.elements.data,
                &received,
                original_count,
                recovery_count,
                chunk_size,
            );
            let erasures = erasures_low(
                original_count,
                recovery_count,
                chunk_size,
                size,
                &received,
                &tables,
            );

            let mut decoder = ElementWork {
                elements: Elements {
                    data: shards,
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            decode_low(
                &mut decoder,
                original_count,
                recovery_count,
                &erasures,
                &received,
                compute_recovery,
            );
            if i < original_count {
                decoder.elements.data[i] == originals[i]
            } else if i < chunk_size || i >= chunk_size + recovery_count {
                true
            } else {
                !compute_recovery
                    || decoder.elements.data[i] == encoder.elements.data[i - chunk_size]
            }
        }
    }
}
