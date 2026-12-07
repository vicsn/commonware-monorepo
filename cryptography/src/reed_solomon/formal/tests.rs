//! Runs every claim on production's functions.

use super::claims;
use crate::reed_solomon::engine::{
    Engine, GF_BITS, GF_MODULUS, GF_ORDER, GfElement, SHARD_CHUNK_BYTES, Scalar,
    tables::{get_exp_log, get_skew},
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

/// Every entry of the skew table, which is not under proof: the butterfly coefficient of layer
/// `m` for a block at offset `j`, a multiple of `2^(m + 1)`, is the element `j >> m`. With
/// `cantor_basis_is_cantor` that is the value at the point `j` of the polynomial vanishing on the
/// span of the first `m` basis elements, which the additive FFT calls for.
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
        Ok(())
    });
}
