//! The claims: each function returns `true` on every input.
//!
//! An element of the field is a `u16` of coordinates in the Cantor basis, and
//! [`cantor_to_polynomial`] gives the polynomial over GF(2) it stands for. Production multiplies
//! an element by the element with a given logarithm, so the claims quantify over logarithms:
//! every element but zero has one (`exp_inverts_log`).

use super::{
    super::engine::field::{
        GF_BITS, GF_MODULUS, GfElement, SHARD_CHUNK_BYTES, add_mod, mul, mul16, mul16_add_chunk,
        mul16_chunk, sub_mod,
    },
    harness::{mul16_entry, tables},
    reference::{X, cantor_to_polynomial, element, polynomial_mul},
};

/// The change of basis is linear: the polynomial of a XOR is the sum of the polynomials.
pub fn cantor_basis_is_linear(a: GfElement, b: GfElement) -> bool {
    cantor_to_polynomial(a ^ b) == cantor_to_polynomial(a) ^ cantor_to_polynomial(b)
}

/// The Cantor basis is a basis: different coordinates stand for different polynomials.
pub fn cantor_basis_is_independent(a: GfElement, b: GfElement) -> bool {
    a == b || cantor_to_polynomial(a) != cantor_to_polynomial(b)
}

/// The basis is a Cantor basis: its first element is one and every other element `b` satisfies
/// `b^2 + b = ` the element before it. In Cantor coordinates basis element `i` is `1 << i`.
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

/// The exponentiation table lists the powers of `x`: entry zero is one and each entry is the
/// previous one times `x`, up to entry `GF_MODULUS`.
pub fn exp_is_power_of_x(e: GfElement) -> bool {
    let tables = tables();
    if e == 0 {
        cantor_to_polynomial(tables.exp[0]) == 1
    } else {
        let previous = cantor_to_polynomial(tables.exp[(e - 1) as usize]);
        cantor_to_polynomial(tables.exp[e as usize]) == polynomial_mul(previous, X)
    }
}

/// The logarithm table inverts the exponentiation table below `GF_MODULUS`, so the powers
/// `x^0, ..., x^(GF_MODULUS - 1)` are distinct, and entry `GF_MODULUS` is one again.
pub fn log_inverts_exp(e: GfElement) -> bool {
    let tables = tables();
    if e == GF_MODULUS {
        tables.exp[e as usize] == tables.exp[0]
    } else {
        tables.log[tables.exp[e as usize] as usize] == e
    }
}

/// The exponentiation table inverts the logarithm table: every element but zero is the power
/// of `x` that its logarithm, below `GF_MODULUS`, names. Zero maps to `GF_MODULUS`.
pub fn exp_inverts_log(a: GfElement) -> bool {
    let tables = tables();
    let log_a = tables.log[a as usize];
    if a == 0 {
        log_a == GF_MODULUS
    } else {
        log_a < GF_MODULUS && tables.exp[log_a as usize] == a
    }
}

/// Production's multiplication is multiplication of polynomials modulo `GF_POLYNOMIAL`: for
/// every element `a` and every logarithm `log_m`, the polynomial of `mul(a, log_m)` is the
/// product of the polynomial of `a` and the polynomial of the element with logarithm `log_m`.
pub fn mul_is_polynomial_mul(a: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let m = tables.exp[log_m as usize];
    let product = mul(a, log_m, &tables.exp, &tables.log);
    cantor_to_polynomial(product)
        == polynomial_mul(cantor_to_polynomial(a), cantor_to_polynomial(m))
}

/// Every element but zero has an inverse, so the polynomials modulo `GF_POLYNOMIAL` are a
/// field: the product of `a` and the element with logarithm `GF_MODULUS - log(a)` is one.
pub fn nonzero_has_inverse(a: GfElement) -> bool {
    let tables = tables();
    let log_inverse = GF_MODULUS - tables.log[a as usize];
    a == 0 || mul(a, log_inverse, &tables.exp, &tables.log) == tables.exp[0]
}

/// Multiplication distributes over addition, which is XOR.
pub fn mul_distributes_over_xor(a: GfElement, b: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let sum = mul(a ^ b, log_m, &tables.exp, &tables.log);
    sum == mul(a, log_m, &tables.exp, &tables.log) ^ mul(b, log_m, &tables.exp, &tables.log)
}

/// Multiplying by two logarithms in turn multiplies by their sum modulo `GF_MODULUS`.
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

/// `add_mod` adds and `sub_mod` subtracts modulo `GF_MODULUS`, with results that fit a table
/// index.
pub fn add_mod_and_sub_mod_are_modular(a: GfElement, b: GfElement) -> bool {
    let modulus = GF_MODULUS as u32;
    let sum = add_mod(a, b) as u32;
    let difference = sub_mod(a, b) as u32;
    sum % modulus == (a as u32 + b as u32) % modulus
        && (difference + b as u32) % modulus == a as u32 % modulus
}

/// The `Scalar` engine's four lookups, one per nibble of an element, multiply like `mul`.
pub fn mul16_is_mul(a: GfElement, log_m: GfElement) -> bool {
    let tables = tables();
    let lut = mul16_entry(log_m, &tables);
    mul16(&lut, a as u8, (a >> 8) as u8) == mul(a, log_m, &tables.exp, &tables.log)
}

/// The `Scalar` engine multiplies a chunk element by element: element `i` of the product is
/// `mul` of element `i` of the chunk, whatever the other elements are.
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

/// The `Scalar` engine's multiply-and-add works element by element: element `i` of the result
/// is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other elements are.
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
