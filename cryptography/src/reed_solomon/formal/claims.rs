//! The claims: each function returns `true` on every input.
//!
//! An element of the field is a `u16` of coordinates in the Cantor basis, and
//! [`cantor_to_polynomial`] gives the polynomial over GF(2) it stands for. Production multiplies
//! an element by the element with a given logarithm, so the claims quantify over logarithms:
//! every element but zero has one (`exp_inverts_log`).
//!
//! Each claim takes the struct of [`inputs`] named for it, and its doc comment names the fields
//! of that struct in backticks.

#[path = "claims/inputs.rs"]
pub mod inputs;

use super::{
    super::{
        engine::{
            field::{
                GF_BITS, GF_MODULUS, GF_ORDER, GfElement, SHARD_CHUNK_BYTES, add_mod, mul, mul16,
                mul16_add_chunk, mul16_chunk, mul16_entry, new_exp_log, new_skew, sub_mod,
            },
            fwht::{convolve, new_log_walsh},
            transform::{fft, formal_derivative, ifft, transform_fits},
        },
        rate::schedule::{
            Received as _, decode_high, decode_low, encode_high, encode_low,
            high_decoder_work_count, high_encoder_work_count, high_supports, indicator_high,
            low_decoder_work_count, low_encoder_work_count, low_supports, next_power_of_two,
        },
    },
    environment::{
        harness::{
            erasures_low, place_received_high, place_received_low, xor_elements_high,
            xor_elements_low,
        },
        model::{
            elements::Elements,
            rate::{ElementWork, Flags},
            reference::{
                X, cantor_to_polynomial, derivative_coefficient, element, indicator,
                is_codeword_polynomial_high, is_codeword_polynomial_low, is_zero, locator_product,
                logarithm_sum, novel_basis_eval, polynomial_mul, product, received_count_high,
                received_count_low, subspace_polynomial,
            },
        },
    },
};

/// **The Cantor basis is a basis.** (Safety.) For all `a` and `b`, `a == b` or the polynomials of
/// `a` and `b` differ. `cantor_to_polynomial` sums the basis polynomials of the set bits, so the
/// change of basis is linear by its definition, and this claim makes it injective: `CANTOR_BASIS`
/// is a basis, the values of a `u16` are exactly the elements of the field and no two shard values
/// stand for the same element. It depends on production's sixteen constants: an entry of
/// `CANTOR_BASIS` that is the XOR of others breaks it.
/// Depends 74% on trusted code (statement 16%, assumptions 58%, plumbing 0%) of 19 lines.
pub fn cantor_basis_is_independent(input: &inputs::CantorBasisIsIndependent) -> bool {
    input.a == input.b || cantor_to_polynomial(input.a) != cantor_to_polynomial(input.b)
}

/// **The basis is a Cantor basis.** (Safety.) For `i == 0`, basis element zero is the polynomial
/// one. For `0 < i < GF_BITS`, basis element `i`, which is `1 << i` in Cantor coordinates,
/// satisfies `b^2 + b = ` basis element `i - 1`, with the square computed by production's `mul`. A
/// larger `i` says nothing. The additive FFT and the formal derivative rest on this identity: the
/// proof of `subspace_polynomial_is_shift` uses it, and that claim fixes the skew table and the
/// novel basis. Most bases fail it, and so do tables built for another polynomial than the one
/// `CANTOR_BASIS` is chosen for.
/// Depends 24% on trusted code (statement 13%, assumptions 11%, plumbing 0%) of 101 lines.
pub fn cantor_basis_is_cantor(input: &inputs::CantorBasisIsCantor) -> bool {
    let i = input.i;
    if i == 0 {
        cantor_to_polynomial(1) == 1
    } else if i >= GF_BITS {
        true
    } else {
        let tables = new_exp_log();
        let b: GfElement = 1 << i;
        let square = mul(b, tables.log[b as usize], &tables.exp, &tables.log);
        square ^ b == 1 << (i - 1)
    }
}

/// **The exponentiation table lists the powers of `x`.** (Safety.) Read as polynomials, entry zero
/// of production's `exp` is one, and every other entry `e` is entry `e - 1` times `x` modulo
/// `GF_POLYNOMIAL`. Every engine multiplies through `exp`, so a generator that steps by another
/// element, reduces by another polynomial or stores an entry outside the Cantor basis gives wrong
/// products. It fixes the value of each entry, not only its type, and with `log_inverts_exp` it
/// proves that `x` generates the multiplicative group, which no claim assumes.
/// Depends 41% on trusted code (statement 9%, assumptions 32%, plumbing 0%) of 111 lines.
pub fn exp_is_power_of_x(input: &inputs::ExpIsPowerOfX) -> bool {
    let e = input.e;
    let tables = new_exp_log();
    if e == 0 {
        cantor_to_polynomial(tables.exp[0]) == 1
    } else {
        let previous = cantor_to_polynomial(tables.exp[(e - 1) as usize]);
        cantor_to_polynomial(tables.exp[e as usize]) == polynomial_mul(previous, X)
    }
}

/// **The logarithm table inverts the exponentiation table.** (Safety.) For `e < GF_MODULUS`,
/// `log[exp[e]] == e`, so the powers `x^0, ..., x^(GF_MODULUS - 1)` are distinct, and
/// `exp[GF_MODULUS]` equals `exp[0]`, which is one. If `x` had a smaller order the powers would
/// repeat and `mul` would multiply by the wrong element for some logarithms, so the claim fails
/// unless `GF_POLYNOMIAL` is primitive. The last entry matters because `mul` reads it when the sum
/// of logarithms is `GF_MODULUS`, the second encoding of zero.
/// Depends 12% on trusted code (statement 12%, assumptions 0%, plumbing 0%) of 75 lines.
pub fn log_inverts_exp(input: &inputs::LogInvertsExp) -> bool {
    let e = input.e;
    let tables = new_exp_log();
    if e == GF_MODULUS {
        tables.exp[e as usize] == tables.exp[0]
    } else {
        tables.log[tables.exp[e as usize] as usize] == e
    }
}

/// **Every element but zero has a logarithm.** (Safety.) `log[0]` is `GF_MODULUS`, and for
/// `a != 0`, `log[a]` is below `GF_MODULUS` and `exp[log[a]] == a`. The claims about `mul` quantify
/// over logarithms, so this is what makes them cover every nonzero multiplier, and
/// `nonzero_has_inverse` reads `log[a]` of any `a`. A logarithm table that leaves an element
/// unwritten, or gives zero a logarithm below `GF_MODULUS`, fails it.
/// Depends 13% on trusted code (statement 13%, assumptions 0%, plumbing 0%) of 76 lines.
pub fn exp_inverts_log(input: &inputs::ExpInvertsLog) -> bool {
    let a = input.a;
    let tables = new_exp_log();
    let log_a = tables.log[a as usize];
    if a == 0 {
        log_a == GF_MODULUS
    } else {
        log_a < GF_MODULUS && tables.exp[log_a as usize] == a
    }
}

/// **`mul` is the field product.** (Safety.) For every element `a` and every logarithm `log_m`,
/// including `0` and `GF_MODULUS`, which both name one, the polynomial of `mul(a, log_m)` is the
/// product modulo `GF_POLYNOMIAL` of the polynomials of `a` and of `exp[log_m]`. Every engine
/// multiplies through `mul` or through lookups proved equal to it (`mul16_is_mul`), so a wrong
/// product here would corrupt recovery shards without any error. It compares production with
/// `polynomial_mul`, which uses no table, and covers zero, which has no logarithm and which `mul`
/// handles apart.
/// Depends 36% on trusted code (statement 8%, assumptions 28%, plumbing 0%) of 120 lines.
pub fn mul_is_polynomial_mul(input: &inputs::MulIsPolynomialMul) -> bool {
    let a = input.a;
    let log_m = input.log_m;
    let tables = new_exp_log();
    let m = tables.exp[log_m as usize];
    let product = mul(a, log_m, &tables.exp, &tables.log);
    cantor_to_polynomial(product)
        == polynomial_mul(cantor_to_polynomial(a), cantor_to_polynomial(m))
}

/// **Every element but zero has an inverse.** (Safety.) For `a != 0`, `mul(a, GF_MODULUS - log[a])`
/// is one, so the polynomials modulo `GF_POLYNOMIAL` are a field. The decoders divide by the
/// derivative of the erasure locator by multiplying through `GF_MODULUS` minus its logarithm, and
/// recovery is wrong if that does not invert. For `a == 1` the logarithm passed is `GF_MODULUS`, so
/// the claim also checks the second encoding of one.
/// Depends 7% on trusted code (statement 7%, assumptions 0%, plumbing 0%) of 83 lines.
pub fn nonzero_has_inverse(input: &inputs::NonzeroHasInverse) -> bool {
    let a = input.a;
    let tables = new_exp_log();
    let log_inverse = GF_MODULUS - tables.log[a as usize];
    a == 0 || mul(a, log_inverse, &tables.exp, &tables.log) == tables.exp[0]
}

/// **Multiplication distributes over addition.** (Safety.) For all `a`, `b` and `log_m`,
/// `mul(a ^ b, log_m)` is `mul(a, log_m) ^ mul(b, log_m)`. The butterflies of the transforms and
/// the linearity of the encoders (`encode_high_is_linear`, `encode_low_is_linear`) rest on it.
/// `mul` works through logarithms, which turn products into sums, so distributivity over XOR holds
/// only because the tables are those of a field and zero is handled apart.
/// Depends 9% on trusted code (statement 9%, assumptions 0%, plumbing 0%) of 85 lines.
pub fn mul_distributes_over_xor(input: &inputs::MulDistributesOverXor) -> bool {
    let a = input.a;
    let b = input.b;
    let log_m = input.log_m;
    let tables = new_exp_log();
    let sum = mul(a ^ b, log_m, &tables.exp, &tables.log);
    sum == mul(a, log_m, &tables.exp, &tables.log) ^ mul(b, log_m, &tables.exp, &tables.log)
}

/// **Multiplying by two logarithms in turn multiplies by their sum.** (Safety.) For all `a`,
/// `log_m` and `log_n`, `mul(mul(a, log_m), log_n)` is `mul(a, add_mod(log_m, log_n))`. The
/// decoders multiply through a sum of logarithms (`convolve_sums_logarithms`), and that is a
/// product of elements only by this law (`locator_multiplies`). It covers sums that reach or pass
/// `GF_MODULUS`, where an `add_mod` that reduced modulo 65536 would give the wrong element.
/// Depends 14% on trusted code (statement 14%, assumptions 0%, plumbing 0%) of 90 lines.
pub fn mul_adds_logarithms(input: &inputs::MulAddsLogarithms) -> bool {
    let a = input.a;
    let log_m = input.log_m;
    let log_n = input.log_n;
    let tables = new_exp_log();
    let twice = mul(
        mul(a, log_m, &tables.exp, &tables.log),
        log_n,
        &tables.exp,
        &tables.log,
    );
    twice == mul(a, add_mod(log_m, log_n), &tables.exp, &tables.log)
}

/// **`add_mod` and `sub_mod` are modular.** (Safety.) For all `a` and `b`, `add_mod(a, b)` is
/// congruent to `a + b` and `sub_mod(a, b)` to `a - b` modulo `GF_MODULUS`, with results that fit a
/// table index. They compute the logarithms that `mul` looks up and the butterflies of the Walsh
/// transform (`convolve_sums_logarithms`). Both fold a carry or borrow back in, and an
/// implementation that drops it is off by one exactly on the sums that wrap, which the claim covers
/// along with the second encoding `GF_MODULUS` of zero.
/// Depends 47% on trusted code (statement 47%, assumptions 0%, plumbing 0%) of 19 lines.
pub fn add_mod_and_sub_mod_are_modular(input: &inputs::AddModAndSubModAreModular) -> bool {
    let a = input.a;
    let b = input.b;
    let modulus = GF_MODULUS as u32;
    let sum = add_mod(a, b) as u32;
    let difference = sub_mod(a, b) as u32;
    sum % modulus == (a as u32 + b as u32) % modulus
        && (difference + b as u32) % modulus == a as u32 % modulus
}

/// **The `Scalar` engine's lookups multiply like `mul`.** (Safety.) For every element `a` and
/// logarithm `log_m`, `mul16` on the four nibble tables that production builds for `log_m` returns
/// `mul(a, log_m)`. The portable `Scalar` engine multiplies every chunk through these tables, so a
/// wrong shift or table index corrupts its shards. The tables hold products of nibbles only, so the
/// claim needs `mul_distributes_over_xor` and holds for no other split of the element.
/// Depends 7% on trusted code (statement 7%, assumptions 0%, plumbing 0%) of 102 lines.
pub fn mul16_is_mul(input: &inputs::Mul16IsMul) -> bool {
    let a = input.a;
    let log_m = input.log_m;
    let tables = new_exp_log();
    let lut = mul16_entry(log_m, &tables.exp, &tables.log);
    mul16(&lut, a as u8, (a >> 8) as u8) == mul(a, log_m, &tables.exp, &tables.log)
}

/// **The `Scalar` engine multiplies a chunk element by element.** (Safety.) For every `chunk`,
/// logarithm `log_m` and `i` below `SHARD_CHUNK_BYTES / 2`, element `i` of the result of
/// `mul16_chunk` is `mul` of element `i` of `chunk`, whatever the other elements are. An element is
/// split between byte `i` and byte `i + SHARD_CHUNK_BYTES / 2`, so a layout bug would mix
/// neighbouring elements. This is what lets results about one element per shard apply to this
/// primitive on chunks.
/// Depends 14% on trusted code (statement 12%, assumptions 2%, plumbing 0%) of 122 lines.
pub fn chunk_mul_is_elementwise(input: &inputs::ChunkMulIsElementwise) -> bool {
    let chunk = input.chunk;
    let log_m = input.log_m;
    let i = input.i;
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = new_exp_log();
        let lut = mul16_entry(log_m, &tables.exp, &tables.log);
        let mut product = chunk;
        mul16_chunk(&lut, &mut product);
        element(&product, i) == mul(element(&chunk, i), log_m, &tables.exp, &tables.log)
    }
}

/// **The `Scalar` engine's multiply-and-add works element by element.** (Safety.) For all chunks
/// `x` and `y`, logarithm `log_m` and `i` below `SHARD_CHUNK_BYTES / 2`, element `i` of `x` after
/// `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other
/// elements are. It is the butterfly step of the `Scalar` transforms on chunks. As in
/// `chunk_mul_is_elementwise`, the split of each element across two bytes rules out a layout that
/// mixes neighbours.
/// Depends 15% on trusted code (statement 13%, assumptions 2%, plumbing 0%) of 128 lines.
pub fn chunk_mul_add_is_elementwise(input: &inputs::ChunkMulAddIsElementwise) -> bool {
    let x = input.x;
    let y = input.y;
    let log_m = input.log_m;
    let i = input.i;
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = new_exp_log();
        let lut = mul16_entry(log_m, &tables.exp, &tables.log);
        let mut sum = x;
        mul16_add_chunk(&lut, &mut sum, &y);
        let product = mul(element(&y, i), log_m, &tables.exp, &tables.log);
        element(&sum, i) == element(&x, i) ^ product
    }
}

/// **The subspace polynomials are shifts.** (Safety.) For `m < GF_BITS` and every `x`, the
/// polynomial vanishing on the span of the first `m` basis elements has the value `x >> m` at `x`.
/// So it is linear over XOR, its value at basis element `m` is one, and it is constant on each
/// coset of the span. The skew table and the novel basis of the transforms are defined through
/// these polynomials, and `skew_holds_shifted_offsets` relies on their values. It computes each
/// value as `2^m` products through production's `mul` and holds only for a Cantor basis
/// (`cantor_basis_is_cantor`).
/// Depends 26% on trusted code (statement 10%, assumptions 16%, plumbing 0%) of 104 lines.
pub fn subspace_polynomial_is_shift(input: &inputs::SubspacePolynomialIsShift) -> bool {
    let m = input.m;
    let x = input.x;
    if m >= GF_BITS {
        true
    } else {
        let tables = new_exp_log();
        subspace_polynomial(m, x, &tables.exp, &tables.log) == x >> m
    }
}

/// **The skew table holds the logarithms of the subspace polynomials at the blocks' offsets.**
/// (Safety.) For `m < GF_BITS` and `j` a multiple of `2^(m + 1)`, entry `j + 2^m - 1` of the table
/// that production's `fill_skew` generates is the logarithm of `j >> m`, which is `GF_MODULUS` for
/// zero. These are all the entries. The FFT and IFFT read each butterfly's factor from this table,
/// so a wrong entry gives wrong transform outputs. The claim fixes the value of every entry,
/// including the `GF_MODULUS` that marks a zero factor.
/// Depends 12% on trusted code (statement 12%, assumptions 0%, plumbing 0%) of 155 lines.
pub fn skew_holds_shifted_offsets(input: &inputs::SkewHoldsShiftedOffsets) -> bool {
    let m = input.m;
    let j = input.j;
    if m >= GF_BITS || j >= GF_ORDER {
        true
    } else {
        let width = 1usize << m;
        let index = j + width - 1;
        let remainder = j % (2 * width);
        if remainder != 0 || index >= GF_MODULUS as usize {
            true
        } else {
            let tables = new_exp_log();
            let skew = new_skew(&tables.exp, &tables.log);
            skew[index] == tables.log[j >> m]
        }
    }
}

/// **The Walsh transforms compute the logarithm of the erasure locator.** (Safety.) Let the erased
/// positions be the `j < truncated_size` with `erased[j]`, among `n = erased.len()` positions, a
/// power of two up to `GF_ORDER`. On their indicator and the kernel production generates for `n`,
/// production's `convolve` leaves at every position `i` a number congruent modulo `GF_MODULUS` to
/// the sum of the logarithms of `i ^ j` over the erased `j` other than `i`. Both decoders compute
/// the erasure locator this way, so a wrong kernel or a truncated pass that skips nonzero entries
/// would give wrong recovered shards. It holds for every erasure pattern and every
/// `truncated_size`, and fixes each result modulo `GF_MODULUS`.
/// Depends 16% on trusted code (statement 7%, assumptions 9%, plumbing 0%) of 241 lines.
pub fn convolve_sums_logarithms(input: &inputs::ConvolveSumsLogarithms) -> bool {
    let erased = &input.erased;
    let truncated_size = input.truncated_size;
    let i = input.i;
    let n = erased.len();
    if !n.is_power_of_two() || n > GF_ORDER || truncated_size > n || i >= n {
        true
    } else {
        let tables = new_exp_log();
        let kernel = new_log_walsh(n, &tables.log);
        let mut data = indicator(erased, truncated_size);
        convolve(&mut data, truncated_size, &kernel);
        let modulus = GF_MODULUS as u64;
        data[i] as u64 % modulus == logarithm_sum(erased, truncated_size, i, &tables.log) % modulus
    }
}

/// **The locator's logarithm multiplies and divides by the locator.** (Safety.) Same erased
/// positions as `convolve_sums_logarithms`. Multiplying through the number that `convolve` leaves
/// at position `i` multiplies by the product of `i ^ j` over the erased `j` other than `i`, and
/// multiplying through `GF_MODULUS` minus that number divides by it. The decoders pass both to the
/// engine as logarithms, where `0` and `GF_MODULUS` both name one. These are the two
/// multiplications of the decoders, which `decode_high_restores_erasures` and
/// `decode_low_restores_erasures` rely on. `convolve` fixes its result only modulo `GF_MODULUS` and
/// may leave either encoding of one, so the claim checks that `mul` gives the same product for
/// both.
/// Depends 21% on trusted code (statement 8%, assumptions 13%, plumbing 0%) of 265 lines.
pub fn locator_multiplies(input: &inputs::LocatorMultiplies) -> bool {
    let erased = &input.erased;
    let truncated_size = input.truncated_size;
    let i = input.i;
    let a = input.a;
    let n = erased.len();
    if !n.is_power_of_two() || n > GF_ORDER || truncated_size > n || i >= n {
        true
    } else {
        let tables = new_exp_log();
        let kernel = new_log_walsh(n, &tables.log);
        let mut data = indicator(erased, truncated_size);
        convolve(&mut data, truncated_size, &kernel);
        let log_locator = data[i];
        let locator = locator_product(erased, truncated_size, i, &tables.exp, &tables.log);
        let scaled = mul(a, log_locator, &tables.exp, &tables.log);
        let restored = mul(scaled, GF_MODULUS - log_locator, &tables.exp, &tables.log);
        scaled == product(a, locator, &tables.exp, &tables.log) && restored == a
    }
}

/// **The FFT evaluates in the novel basis.** (Safety.) For a block that production's
/// `transform_fits` accepts, which is what `Engine::fft` asserts, and that is aligned in the skew
/// table (`skew_delta` is a multiple of `size` and at most `GF_ORDER - size`), the input block
/// holds the coefficients of a polynomial in the novel basis, and output `t` below
/// `truncated_size` is the value of that polynomial at the point `skew_delta + t`. Stated for the
/// schedule of the `Scalar` engine on one element per shard. The encoders compute every recovery
/// shard and the decoders every restored one with this transform. It holds for every such offset
/// and truncation, so the truncated passes that skip work are covered.
/// Depends 27% on trusted code (statement 7%, assumptions 20%, plumbing 0%) of 394 lines.
pub fn fft_evaluates_novel_basis(input: &inputs::FftEvaluatesNovelBasis) -> bool {
    let data = &input.data;
    let pos = input.pos;
    let size = input.size;
    let truncated_size = input.truncated_size;
    let skew_delta = input.skew_delta;
    let t = input.t;
    let fits = transform_fits(data.len(), pos, size, truncated_size, skew_delta)
        && skew_delta <= GF_ORDER - size
        && skew_delta.is_multiple_of(size);
    if !fits || t >= truncated_size {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let mut shards = Elements {
            data: data.clone(),
            exp: &tables.exp,
            log: &tables.log,
        };
        fft(&mut shards, &skew, pos, size, truncated_size, skew_delta);
        let x = (skew_delta + t) as GfElement;
        let coefficients = &data[pos..pos + size];
        shards.data[pos + t] == novel_basis_eval(coefficients, x, &tables.exp, &tables.log)
    }
}

/// **The IFFT interpolates in the novel basis.** (Safety.) For a block that production's
/// `transform_fits` accepts, which is what `Engine::ifft` asserts, and that is aligned in the skew
/// table (`skew_delta` is a multiple of `size` and at most `GF_ORDER - size`): if the inputs from
/// `truncated_size` on are zero, the output block holds the
/// coefficients of a polynomial in the novel basis whose value at the point `skew_delta + t` is
/// input `t`, for every `t` of the block. Stated for the schedule of the `Scalar` engine on one
/// element per shard. The encoders turn the originals into coefficients with it and the decoders
/// turn the scaled shards into coefficients. Both zero the inputs past `truncated_size` first, so
/// honest runs meet the hypothesis, and the claim fixes the output by every input it must
/// reproduce.
/// Depends 34% on trusted code (statement 7%, assumptions 27%, plumbing 0%) of 430 lines.
pub fn ifft_interpolates_novel_basis(input: &inputs::IfftInterpolatesNovelBasis) -> bool {
    let data = &input.data;
    let pos = input.pos;
    let size = input.size;
    let truncated_size = input.truncated_size;
    let skew_delta = input.skew_delta;
    let t = input.t;
    let fits = transform_fits(data.len(), pos, size, truncated_size, skew_delta)
        && skew_delta <= GF_ORDER - size
        && skew_delta.is_multiple_of(size)
        && t < size;
    if !fits || !is_zero(data, pos + truncated_size, pos + size) {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let value = data[pos + t];
        let mut shards = Elements {
            data: data.clone(),
            exp: &tables.exp,
            log: &tables.log,
        };
        ifft(&mut shards, &skew, pos, size, truncated_size, skew_delta);
        let coefficients = &shards.data[pos..pos + size];
        let x = (skew_delta + t) as GfElement;
        novel_basis_eval(coefficients, x, &tables.exp, &tables.log) == value
    }
}

/// **The formal derivative schedule works coefficient by coefficient.** (Safety.) On `data.len()`
/// shards of one element each, up to `GF_ORDER`, production's `formal_derivative` leaves in shard
/// `k` the element `k` of `data` plus the elements `k + 2^b` over the clear bits `b` of `k` with
/// `k + 2^b` below `data.len()`. These are the coefficients of the polynomial plus its derivative,
/// which is the derivative wherever the polynomial vanishes. Both decoders read the derivative of
/// the codeword times the locator at the erased points, where that product vanishes. A schedule
/// that summed over the set bits, or ran past the shard count, would fail it.
/// Depends 36% on trusted code (statement 12%, assumptions 24%, plumbing 0%) of 158 lines.
pub fn formal_derivative_is_coefficientwise(
    input: &inputs::FormalDerivativeIsCoefficientwise,
) -> bool {
    let data = &input.data;
    let k = input.k;
    if data.len() > GF_ORDER || k >= data.len() {
        true
    } else {
        let tables = new_exp_log();
        let expected = derivative_coefficient(data, k);
        let mut elements = Elements {
            data: data.clone(),
            exp: &tables.exp,
            log: &tables.log,
        };
        formal_derivative(&mut elements, 0);
        elements.data[k] == expected
    }
}

/// **The high-rate encoder evaluates the codeword polynomial.** (Safety.) For counts that
/// production's `high_supports` accepts, which is `HighRate::supports`, production gives the chunk
/// size `chunk_size` (`next_power_of_two` of `recovery_count`) and the number `size` of decoding
/// points (`high_decoder_work_count`). `work` is the encoder's work buffer of
/// `high_encoder_work_count` shards: the originals at `0..original_count`, then anything. For every
/// polynomial of degree below `size - chunk_size`, given by its `coefficients` in the novel basis,
/// whose value at the point `chunk_size + j` is original `j` and which is zero at the points from
/// `chunk_size + original_count` up to `size`: production's `encode_high` leaves in shard `i` below
/// `recovery_count` the value of that polynomial at the point `i`. Stated on one element per shard.
/// It rules out recovery shards that are not values of the codeword, such as a missed chunk of
/// originals or a wrong offset, and garbage after the originals cannot change them. Exactly one
/// such polynomial exists (`codeword_exists` and `codeword_unique` in Lean), so the hypothesis
/// holds for every input and the claim fixes each recovery shard.
/// Depends 34% on trusted code (statement 6%, assumptions 28%, plumbing 0%) of 690 lines.
pub fn encode_high_evaluates_codeword_polynomial(
    input: &inputs::EncodeHighEvaluatesCodewordPolynomial,
) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let coefficients = &input.coefficients;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && work.len() == high_encoder_work_count(original_count, recovery_count)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(recovery_count);
        let size = high_decoder_work_count(original_count, recovery_count);
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        if !is_codeword_polynomial_high(
            coefficients,
            work,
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
                    data: work.clone(),
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_high(&mut work, original_count, recovery_count);
            let x = i as GfElement;
            work.elements.data[i] == novel_basis_eval(coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// **The high-rate encoder is linear.** (Safety.) For counts that production's `high_supports`
/// accepts, recovery element `i` of the XOR of two work buffers `a` and `b` is the XOR of their
/// recovery elements `i`. Each buffer holds its originals at `0..original_count`, then anything
/// up to production's `high_encoder_work_count` shards. Recovery shards must be linear in the
/// originals for the code to be the linear code
/// that the decoders invert. `encode_high_evaluates_codeword_polynomial` implies it only together
/// with the existence of a codeword polynomial for every input, which is a Lean theorem and not a
/// claim; this claim states linearity on production's outputs with no codeword hypothesis, so an
/// encoder that added a constant or depended on its inputs in any nonlinear way would fail it.
/// Depends 30% on trusted code (statement 7%, assumptions 21%, plumbing 2%) of 640 lines.
pub fn encode_high_is_linear(input: &inputs::EncodeHighIsLinear) -> bool {
    let a = &input.a;
    let b = &input.b;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && a.len() == high_encoder_work_count(original_count, recovery_count)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let sum = xor_elements_high(a, b);
        let mut work_a = ElementWork {
            elements: Elements {
                data: a.clone(),
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_high(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork {
            elements: Elements {
                data: b.clone(),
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

/// **The high-rate decoder restores every erased shard from any `original_count` shards of a
/// codeword.** (Safety.)
///
/// `work` is the encoder's work buffer as in `encode_high_evaluates_codeword_polynomial`, and the
/// codeword is its originals with the recovery elements that production's `encode_high` computes.
/// `received` marks the positions of the decoder's work buffer that hold a shard: recovery element
/// `i` goes to position `i` and original `j` to position `chunk_size + j`. `shards` is the
/// decoder's work buffer, of the `size` shards that production's `high_decoder_work_count` gives,
/// before the received shards are put in, so every other position holds anything. If at least `original_count` shards are received, then after the erasure locator that
/// the decoder computes (`indicator_high` and `convolve` as `rate_high::eval_erasures` runs them,
/// on the kernel production generates for `size` positions)
/// and production's `decode_high`, every position of a missing original holds that original, and
/// with `compute_recovery` every position of a missing recovery shard holds that recovery element.
/// Stated on one element per shard, for position `i`.
///
/// This is the MDS property: no choice of `original_count` received shards, and no leftover
/// contents of the buffer, makes the decoder return a wrong original. Every honest run with enough
/// shards meets the hypothesis, and the claim fixes each restored value.
/// Depends 27% on trusted code (statement 8%, assumptions 16%, plumbing 3%) of 961 lines.
pub fn decode_high_restores_erasures(input: &inputs::DecodeHighRestoresErasures) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let shards = &input.shards;
    let compute_recovery = input.compute_recovery;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && work.len() == high_encoder_work_count(original_count, recovery_count)
        && shards.len() == high_decoder_work_count(original_count, recovery_count);
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(recovery_count);
        let size = shards.len();
        let received = Flags {
            data: input.received.clone(),
        };
        let count = received_count_high(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = new_exp_log();
            let skew = new_skew(&tables.exp, &tables.log);

            // The codeword.
            let mut encoder = ElementWork {
                elements: Elements {
                    data: work.clone(),
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_high(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_high(
                shards.clone(),
                work,
                &encoder.elements.data,
                &received,
                original_count,
                recovery_count,
                chunk_size,
            );
            let kernel = new_log_walsh(size, &tables.log);
            let mut erasures = vec![0; size];
            let end = indicator_high(&mut erasures, original_count, recovery_count, &received);
            convolve(&mut erasures, end, &kernel);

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
                decoder.elements.data[i] == work[i - chunk_size]
            }
        }
    }
}

/// **The low-rate encoder evaluates the codeword polynomial.** (Safety.) For counts that
/// production's `low_supports` accepts, which is `LowRate::supports`, production gives the chunk
/// size `chunk_size` (`next_power_of_two` of `original_count`). `work` is the encoder's work buffer
/// of `low_encoder_work_count` shards: the originals at `0..original_count`, then anything. For
/// every polynomial of degree below
/// `chunk_size`, given by its `coefficients` in the novel basis, whose value at the point `j` is
/// original `j` and which is zero at the points from `original_count` up to `chunk_size`:
/// production's `encode_low` leaves in shard `i` below `recovery_count` the value of that
/// polynomial at the point `chunk_size + i`. Stated on one element per shard. It rules out recovery
/// shards that are not values of the codeword, such as a wrong chunk offset or unzeroed padding.
/// Exactly one such polynomial exists (`codeword_exists` and `codeword_unique` in Lean), so the
/// hypothesis holds for every input and the claim fixes each recovery shard.
/// Depends 34% on trusted code (statement 6%, assumptions 28%, plumbing 0%) of 680 lines.
pub fn encode_low_evaluates_codeword_polynomial(
    input: &inputs::EncodeLowEvaluatesCodewordPolynomial,
) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let coefficients = &input.coefficients;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && work.len() == low_encoder_work_count(original_count, recovery_count)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(original_count);
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        if !is_codeword_polynomial_low(
            coefficients,
            work,
            original_count,
            chunk_size,
            &tables.exp,
            &tables.log,
        ) {
            true
        } else {
            let mut work = ElementWork {
                elements: Elements {
                    data: work.clone(),
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_low(&mut work, original_count, recovery_count);
            let x = (chunk_size + i) as GfElement;
            work.elements.data[i] == novel_basis_eval(coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// **The low-rate encoder is linear.** (Safety.) For counts that production's `low_supports`
/// accepts, recovery element `i` of the XOR of two work buffers `a` and `b` is the XOR of their
/// recovery elements `i`. Each buffer holds its originals at `0..original_count`, then anything
/// up to production's `low_encoder_work_count` shards. Recovery shards must be linear in the
/// originals for the code to be the linear code
/// that the decoders invert. `encode_low_evaluates_codeword_polynomial` implies it only together
/// with the existence of a codeword polynomial for every input, which is a Lean theorem and not a
/// claim; this claim states linearity on production's outputs with no codeword hypothesis, so an
/// encoder that added a constant or depended on its inputs in any nonlinear way would fail it.
/// Depends 30% on trusted code (statement 7%, assumptions 21%, plumbing 2%) of 637 lines.
pub fn encode_low_is_linear(input: &inputs::EncodeLowIsLinear) -> bool {
    let a = &input.a;
    let b = &input.b;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && a.len() == low_encoder_work_count(original_count, recovery_count)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let sum = xor_elements_low(a, b);
        let mut work_a = ElementWork {
            elements: Elements {
                data: a.clone(),
                exp: &tables.exp,
                log: &tables.log,
            },
            skew: &skew,
        };
        encode_low(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork {
            elements: Elements {
                data: b.clone(),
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

/// **The low-rate decoder restores every erased shard from any `original_count` shards of a
/// codeword.** (Safety.)
///
/// `work` is the encoder's work buffer as in `encode_low_evaluates_codeword_polynomial`, and the
/// codeword is its originals with the recovery elements that production's `encode_low` computes.
/// `received` marks the positions of the decoder's work buffer that hold a shard: original `j` goes
/// to position `j` and recovery element `i` to position `chunk_size + i`. `shards` is the decoder's
/// work buffer, of the `size` shards that production's `low_decoder_work_count` gives, before the
/// received shards are put in, so every other position holds anything. If at
/// least `original_count` shards are received, then after the erasure locator that the decoder
/// computes (`erasures_low`: `locator_direct` for a domain of at most `DIRECT_EVALUATION_LIMIT`
/// positions, else `indicator_low`, `convolve` on the kernel production generates for `size`
/// positions and `negate_logs`) and
/// production's `decode_low`, every position of a missing original holds that original, and with
/// `compute_recovery` every position of a missing recovery shard holds that recovery element.
/// Stated on one element per shard, for position `i`.
///
/// This is the MDS property: no choice of `original_count` received shards, and no leftover
/// contents of the buffer, makes the decoder return a wrong original. Every honest run with enough
/// shards meets the hypothesis, it covers both paths of the erasure locator, and the claim fixes
/// each restored value.
/// Depends 28% on trusted code (statement 8%, assumptions 15%, plumbing 5%) of 1038 lines.
pub fn decode_low_restores_erasures(input: &inputs::DecodeLowRestoresErasures) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let shards = &input.shards;
    let compute_recovery = input.compute_recovery;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && work.len() == low_encoder_work_count(original_count, recovery_count)
        && shards.len() == low_decoder_work_count(original_count, recovery_count);
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(original_count);
        let size = shards.len();
        let received = Flags {
            data: input.received.clone(),
        };
        let count = received_count_low(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = new_exp_log();
            let skew = new_skew(&tables.exp, &tables.log);

            // The codeword.
            let mut encoder = ElementWork {
                elements: Elements {
                    data: work.clone(),
                    exp: &tables.exp,
                    log: &tables.log,
                },
                skew: &skew,
            };
            encode_low(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_low(
                shards.clone(),
                work,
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
                decoder.elements.data[i] == work[i]
            } else if i < chunk_size || i >= chunk_size + recovery_count {
                true
            } else {
                !compute_recovery
                    || decoder.elements.data[i] == encoder.elements.data[i - chunk_size]
            }
        }
    }
}
