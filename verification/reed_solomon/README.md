# Reed-Solomon field arithmetic, proved in Lean

The Reed-Solomon codec of [`cryptography/src/reed_solomon`](../../cryptography/src/reed_solomon)
works over GF(2^16). Every engine multiplies through the logarithm tables that
[`engine/field.rs`](../../cryptography/src/reed_solomon/engine/field.rs) builds, and the portable
`Scalar` engine multiplies whole chunks through that file's nibble lookups. This crate proves, in
Lean, that those functions compute the field GF(2)[x] / (x^16 + x^5 + x^3 + x^2 + 1) and act on
each element of a chunk independently. It follows [`verification/sake`](../sake/README.md): each
claim is a Rust function that returns `true`, Aeneas extracts it, and Lean proves it returns `true`
on every input.

This is the first layer of the codec. The transforms, the encoders and the decoders are not
proved: see [what is not proved](#what-is-not-proved) and [`PLAN.md`](PLAN.md).

## What an auditor reads

Only Rust. Everything added to verify the arithmetic lives in one module beside the codec,
[`reed_solomon/formal.rs`](../../cryptography/src/reed_solomon/formal.rs), compiled only for tests:

- [`engine/field.rs`](../../cryptography/src/reed_solomon/engine/field.rs): the code under proof,
  which has no imports. This crate compiles it unchanged. It holds the constants, `add_mod` and
  `sub_mod`, `mul`, the table generation `fill_exp_log`, and the `Scalar` engine's lookups
  `fill_mul16_entry`, `mul16`, `mul16_chunk` and `mul16_add_chunk`.
  [`tables.rs`](../../cryptography/src/reed_solomon/engine/tables.rs) calls the generators behind
  its lazily initialized statics and
  [`engine_scalar.rs`](../../cryptography/src/reed_solomon/engine/engine_scalar.rs) calls the chunk
  functions once per chunk.
- [`formal/claims.rs`](../../cryptography/src/reed_solomon/formal/claims.rs): the claims. An
  auditor reads all of it.
- [`formal/reference.rs`](../../cryptography/src/reed_solomon/formal/reference.rs): what the
  claims compare production with, so an auditor reads all of it. `polynomial_mul` multiplies two
  polynomials over GF(2) modulo `GF_POLYNOMIAL` by shifting and reducing, without tables.
  `cantor_to_polynomial` gives the polynomial an element stands for: production stores an element
  as its coordinates in `CANTOR_BASIS`. `element` reads element `i` of a chunk from byte `i` (low)
  and byte `i + 32` (high).
- [`formal/harness.rs`](../../cryptography/src/reed_solomon/formal/harness.rs): plumbing that
  runs production's generators on fresh tables for the claims. It adds no assumption.

## What is proved

| Property | Claims |
| --- | --- |
| P1. The Cantor basis is a basis: the change to polynomials is linear and injective, so XOR of elements is addition of polynomials | `cantor_basis_is_linear`, `cantor_basis_is_independent` |
| P2. The basis is a Cantor basis: its first element is one and every other element `b` satisfies `b^2 + b =` the element before it. The additive FFT and the formal derivative rest on this | `cantor_basis_is_cantor` |
| P3. The exponentiation table lists `x^0, x^1, ..., x^65535` and the logarithm table inverts it below 65535: the powers `x^0 .. x^65534` are distinct, `x^65535 = 1`, and every element but zero is the power its logarithm names. So `x` generates the multiplicative group | `exp_is_power_of_x`, `log_inverts_exp`, `exp_inverts_log` |
| P4. `mul(a, log_m)` is the product of the polynomials of `a` and of the element with logarithm `log_m`, modulo `GF_POLYNOMIAL`, for every `a` and every `log_m` including the two encodings `0` and `65535` of one | `mul_is_polynomial_mul` |
| P5. The polynomials modulo `GF_POLYNOMIAL` are a field: every element but zero has an inverse | `nonzero_has_inverse` |
| P6. Multiplication is linear over XOR, and multiplying by two logarithms multiplies by their sum modulo 65535 | `mul_distributes_over_xor`, `mul_adds_logarithms` |
| P7. `add_mod` and `sub_mod`, the arithmetic of logarithms and of the Walsh transform, add and subtract modulo 65535 | `add_mod_and_sub_mod_are_modular` |
| P8. The `Scalar` engine's four nibble lookups multiply like `mul` | `mul16_is_mul` |
| P9. Position independence of the `Scalar` engine's two multiplying primitives: element `i` of `mul16_chunk` is `mul` of element `i`, and element `i` of `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other 31 elements of the chunk are | `chunk_mul_is_elementwise`, `chunk_mul_add_is_elementwise` |

P1 and P3 to P5 say that production's tables and `mul` are the field of 65536 elements, written
in the Cantor basis. No claim assumes that `GF_POLYNOMIAL` is irreducible or that `x` is
primitive: P3 proves the second, and with P4 and P5 it gives the first.

The claims quantify over every input: 2^16 elements and logarithms, and every chunk of 64 bytes.
The tables have 2^16 entries, so the proofs do not evaluate them. Lean proves loop invariants of
the extracted generators against the algebraic definition:

- [`Bits.lean`](lean/CommonwareReedSolomon/Bits.lean), pure mathematics on bit strings:
  multiplication by `x`, XOR-linear maps, the product of two polynomials, that
  `x^16 = x^5 + x^3 + x^2 + 1`, and that the order of `x` is 65535. The order needs `x^65535 = 1`
  and `x^(65535/p) != 1` for the primes `p` of `65535 = 3 * 5 * 17 * 257`; the kernel checks them
  on a list of 256 checkpoints `x^(257 j)`, each 257 steps from the last. Nothing uses
  `native_decide`.
- [`Reference.lean`](lean/CommonwareReedSolomon/Reference.lean) relates the Rust reference
  functions to those definitions.
- [`Tables.lean`](lean/CommonwareReedSolomon/Tables.lean) proves what `fill_exp_log` writes
  (`TableSpec`), for any initial contents of the tables.
- [`Field.lean`](lean/CommonwareReedSolomon/Field.lean),
  [`Scalar.lean`](lean/CommonwareReedSolomon/Scalar.lean) and
  [`Chunk.lean`](lean/CommonwareReedSolomon/Chunk.lean) prove the claims.

[`lean/CommonwareReedSolomon.lean`](lean/CommonwareReedSolomon.lean) runs `#check_claims`, the
generic command of [`verification/lean`](../lean), which fails unless every extracted function of
`formal::claims` has a theorem stating exactly that it returns `true`, using only `propext`,
`Classical.choice` and `Quot.sound`. The trusted base is that of every target: Charon, Aeneas and
its library, Lean, and `Check.lean` and `Prelude.lean` of `verification/lean`.

## Production's tables and engines

The extraction covers `field.rs`, not the glue around it. The tests in
[`formal/tests.rs`](../../cryptography/src/reed_solomon/formal/tests.rs) run every claim on
production's functions, on edge values, random values and inputs chosen by `minifuzz`, and check
that the public `Scalar` engine multiplies chunks as `mul16_chunk` does.
`skew_table_holds_shifted_offsets` checks every entry of the skew table, which is not under
proof: the butterfly coefficient of layer `m` for a block at offset `j` is the element `j >> m`.
These are tests, not proofs. Existing tests tie the rest of production to the proved functions:

- `reed_solomon::fuzz::tests::log_tables_match_independent_field_multiplication` compares the
  lazily initialized tables with an independent multiplication for every logarithm.
- `reed_solomon::fuzz::tests::engines_match_naive_on_field_and_log_edges`,
  `engines_match_naive_on_offset_truncated_and_skewed_transforms`,
  `rate_engines_match_naive_with_partial_chunks_and_mixed_erasures`, `minifuzz_rate_matches_naive`
  and the fuzz targets `reed_solomon_engine` and `reed_solomon_rate` compare every engine the
  host supports, including the SIMD engines, with `Naive`, whose multiplication is `mul` on each
  element.

## What is not proved

| Gap | Why |
| --- | --- |
| Systematic encoding, MDS recovery, linearity and position independence of the encoders and decoders (`rate/`, `wrappers.rs`, `plan.rs`). | Not reached. They need the layers of [`PLAN.md`](PLAN.md): the additive FFT, the erasure locator and the formal derivative. P6 and P9 are their base cases: every operation the `Scalar` engine applies to shard data is an XOR of chunks or one of the two primitives of P9. |
| The skew, Walsh and `Mul128`/GFNI tables, the Walsh transform and `eval_poly`. | Not reached. P7 covers the modular arithmetic they use, and a test checks every entry of the skew table. |
| The transforms of `Scalar` and `Naive` (`fft`, `ifft`), `ShardsRefMut`, `utils::xor` and `formal_derivative`. | Outside `field.rs`: they iterate over slices of chunks through iterators and split borrows, which Aeneas does not translate as written. |
| The `Avx2`, `Avx512` and `Neon` engines. | Unsafe intrinsics cannot be extracted. The differential tests above compare them with `Naive`. |
| The lazily initialized statics of `tables.rs` and the loop of `initialize_mul16` over all multipliers. | Glue around the proved generators; tested. |

## Running it

`bash verification/reed_solomon/check.sh` runs the Rust tests of the module, extracts the crate
again with the pinned Charon and Aeneas (`verification/extract.sh reed_solomon`), fails if the
committed extraction in `lean/CommonwareReedSolomon/Gen` differs, and builds the Lean. `FAST=1`
skips the Rust; arguments name Lean targets to build. A new worktree can copy `lean/.lake` from
another target to avoid building Mathlib and Aeneas again.
