# Reed-Solomon codec, proved in Lean

The Reed-Solomon codec of [`cryptography/src/reed_solomon`](../../cryptography/src/reed_solomon) works over GF(2^16). The
claims run these production files, which the crate here compiles unchanged:

- [`engine/field.rs`](../../cryptography/src/reed_solomon/engine/field.rs), which imports only `Box`: the constants, `add_mod`
  and `sub_mod`, `mul`, the table generation `new_exp_log`, the `Scalar` engine's lookups
  `mul16_entry`, `mul16`, `mul16_chunk` and `mul16_add_chunk`, the layout `element` of a chunk
  (element `i` has its low byte at byte `i` and its high byte at byte `i + 32`), which the
  `Naive` engine reads its elements with and the chunk claims compare through, and the generation
  `new_skew` of the table of butterfly coefficients of the additive FFT. Every engine multiplies
  through the logarithm tables that `new_exp_log` builds, and the portable `Scalar` engine
  multiplies whole chunks through the nibble lookups. The statics of `tables.rs` hold what these
  builders return, so the claims run the functions that fill production's tables.
- [`engine/fwht.rs`](../../cryptography/src/reed_solomon/engine/fwht.rs), which imports only `field.rs`: the Walsh transform
  `fwht`, `convolve`, and the generation `fill_log_walsh` of the Walsh kernels, which
  `new_log_walsh` runs for the kernels shorter than the field.
- [`engine/transform.rs`](../../cryptography/src/reed_solomon/engine/transform.rs): the schedules of `fft`, `ifft` and
  `formal_derivative`, generic over the shards they act on.
- [`rate/schedule.rs`](../../cryptography/src/reed_solomon/rate/schedule.rs): the schedules of the encoders and decoders of
  both rates (`encode_high`, `decode_high`, `encode_low`, `decode_low`, the erasure
  indicators and `locator_direct`), generic over the trait `Work`.

[`tables.rs`](../../cryptography/src/reed_solomon/engine/tables.rs) calls the generators behind its lazily initialized statics,
and [`engine_scalar.rs`](../../cryptography/src/reed_solomon/engine/engine_scalar.rs) calls the chunk functions once per chunk.
The claims prove that these functions compute the field GF(2)[x] / (x^16 + x^5 + x^3 + x^2 + 1)
and act on each element of a chunk independently, that the transforms evaluate and interpolate
polynomials, and that the decoders of both rates restore every erased shard from any
`original_count` shards of a codeword (MDS), on shards of one field element. The public encoders
and decoders around the schedules, which run them on chunks of 32 elements through an engine,
are tested against that model and not proved: see [what is not proved](#what-is-not-proved) and
[`PLAN.md`](PLAN.md). [`verification/README.md`](../README.md) describes the method.

## What an auditor reads

Only Rust. Everything added to verify the codec lives in one module beside it,
[`reed_solomon/formal.rs`](../../cryptography/src/reed_solomon/formal.rs), compiled only for tests and
under the `fuzz` feature:

- [`formal/claims.rs`](../../cryptography/src/reed_solomon/formal/claims.rs): the claims. An auditor reads all of it.
  Each claim takes the struct of
  [`formal/claims/inputs.rs`](../../cryptography/src/reed_solomon/formal/claims/inputs.rs) named for it, which holds
  what the claim quantifies over as owned values; an auditor reads all of it too. The claims
  take no environment: each builds production's tables itself.
- [`formal/environment/model/reference.rs`](../../cryptography/src/reed_solomon/formal/environment/model/reference.rs): what the claims compare
  production with, so an auditor reads all of it. `times_x` multiplies a polynomial by `x` and `polynomial_mul` multiplies two polynomials
  over GF(2) modulo `GF_POLYNOMIAL` by shifting and reducing, without tables.
  `cantor_to_polynomial` gives the polynomial an element stands for: production stores an element
  as its coordinates in `CANTOR_BASIS`. `product` multiplies two elements with production's `mul`, and
  `subspace_polynomial` is the product of `x + u` over the span of the first `m` basis elements.
  `derivative_coefficient` is coefficient `k` of a polynomial plus its derivative: element `k`
  plus the elements `k + 2^b` over the clear bits `b` of `k`.
  `indicator` is one at the erased positions, `logarithm_sum` adds the logarithms of `i ^ j`
  over the erased `j` other than `i`, and `locator_product` multiplies the elements `i ^ j`.
  The supported counts, the chunk size, the encoder's work count and the transform size of each
  rate are not modelled: the claims compute them with production's `low_supports`,
  `high_supports`, `next_power_of_two` and the `*_work_count` functions of `rate/schedule.rs`,
  which `LowRate` and `HighRate` call.
  For the low-rate codec: `is_codeword_polynomial_low` checks that a list of `chunk_size` coefficients in the novel basis
  has the originals as its values at the points below `original_count` and zero up to
  `chunk_size`, and `received_count_low` counts the received shard positions.
  For the high-rate codec: `is_codeword_polynomial_high` checks that a list of `size - chunk_size`
  coefficients in the novel basis has original `j` as its value at the point `chunk_size + j`
  and zero at the points from the end of the originals up to `size`, and `received_count_high`
  counts the received shard positions.
- [`formal/environment/model/elements.rs`](../../cryptography/src/reed_solomon/formal/environment/model/elements.rs) and
  [`formal/environment/model/rate.rs`](../../cryptography/src/reed_solomon/formal/environment/model/rate.rs): shards of one field element each, on
  which the claims run production's schedules of `engine/transform.rs` and
  `rate/schedule.rs`. An auditor reads them to see what the model is.
- [`formal/environment/harness.rs`](../../cryptography/src/reed_solomon/formal/environment/harness.rs): copies and places
  elements for the claims. For the low-rate decoder it puts the received shards where `DecoderWork` puts
  them (`place_received_low`) and computes the erasure locator by the path
  `rate_low::with_erasures` takes for the domain (`erasures_low`). For the high-rate decoder
  `place_received_high` puts the received shards where `DecoderWork` puts them, and
  `xor_elements_high` is the XOR of two lists. It needs little review.
- [`formal/fuzz.rs`](../../cryptography/src/reed_solomon/formal/fuzz.rs): `Claim`, with one variant per input
  struct, and `check`, which runs the claim of a variant. `engine_claims` and `rate_claims`
  draw inputs of bounded size and build the codeword polynomials of the rate claims with
  production's IFFT (`high_coefficients`, `low_coefficients`). The fuzz targets
  `reed_solomon_engine` and `reed_solomon_rate` run them through `fuzz_engine_claims` and
  `fuzz_rate_claims`. It is read as tests.
- [`formal/tests.rs`](../../cryptography/src/reed_solomon/formal/tests.rs): the tests described in
  [production's tables and engines](#productions-tables-and-engines), and `claims_hold_minifuzz`,
  which runs `fuzz.rs` on inputs `minifuzz` chooses.

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| The Cantor basis is a basis: the change to polynomials, linear by the definition of `cantor_to_polynomial` so that XOR of elements is addition of polynomials, is injective | `cantor_basis_is_independent` | Safety |
| The basis is a Cantor basis: its first element is one and every other element `b` satisfies `b^2 + b =` the element before it. The additive FFT and the formal derivative rest on this | `cantor_basis_is_cantor` | Safety |
| The exponentiation table lists `x^0, x^1, ..., x^65535` and the logarithm table inverts it below 65535: the powers `x^0 .. x^65534` are distinct, `x^65535 = 1`, and every element but zero is the power its logarithm names. So `x` generates the multiplicative group | `exp_is_power_of_x`, `log_inverts_exp`, `exp_inverts_log` | Safety |
| `mul(a, log_m)` is the product of the polynomials of `a` and of the element with logarithm `log_m`, modulo `GF_POLYNOMIAL`, for every `a` and every `log_m` including the two encodings `0` and `65535` of one | `mul_is_polynomial_mul` | Safety |
| The polynomials modulo `GF_POLYNOMIAL` are a field: every element but zero has an inverse | `nonzero_has_inverse` | Safety |
| Multiplication is linear over XOR, and multiplying by two logarithms multiplies by their sum modulo 65535 | `mul_distributes_over_xor`, `mul_adds_logarithms` | Safety |
| `add_mod` and `sub_mod`, the arithmetic of logarithms and of the Walsh transform, add and subtract modulo 65535 | `add_mod_and_sub_mod_are_modular` | Safety |
| The `Scalar` engine's four nibble lookups multiply like `mul` | `mul16_is_mul` | Safety |
| Position independence of the `Scalar` engine's two multiplying primitives: element `i` of `mul16_chunk` is `mul` of element `i`, and element `i` of `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other 31 elements of the chunk are | `chunk_mul_is_elementwise`, `chunk_mul_add_is_elementwise` | Safety |
| The polynomial `W_m` that vanishes on the span of the first `m` basis elements is a shift of Cantor coordinates: `W_m(x) = x >> m` for every `m < 16` and every `x`. So `W_m` is linear over XOR, its value at basis element `m` is one, and it is constant on each coset of the span: at offset `j`, a multiple of `2^m`, its value is `j >> m` | `subspace_polynomial_is_shift` | Safety |
| The skew table holds the logarithms of those values at the offsets of the transform's blocks: entry `j + 2^m - 1`, for `m < 16` and `j` a multiple of `2^(m+1)`, is the logarithm of `j >> m`, with `GF_MODULUS` for zero. These are all 65535 entries | `skew_holds_shifted_offsets` | Safety |
| The transforms of the `Scalar` schedule evaluate and interpolate in the novel basis, whose polynomial `j` is the product of `W_i` over the set bits `i` of `j`. For a block of `size` shards of one element each, `size` a power of two up to 65536, and `skew_delta` a multiple of `size` with `skew_delta + size <= 65536`: `fft` leaves in shard `t` below `truncated_size` the value at the point `skew_delta + t` of the polynomial whose coefficients are the input block. If the inputs from `truncated_size` on are zero, `ifft` leaves the coefficients of a polynomial whose value at `skew_delta + t` is input `t`, for every `t` of the block. The second claim states this through the first: the `fft` of the whole output block of `ifft` returns the inputs, and the `fft` evaluates. Both include the truncated passes and the zero coefficients that the skew table stores as `GF_MODULUS` | `fft_evaluates_novel_basis`, `ifft_interpolates_novel_basis` | Safety |
| The Walsh transforms compute the logarithm of the erasure locator. For `n` positions, a power of two up to 65536, and erased positions below `truncated_size`: on their indicator and the kernel that `new_log_walsh` generates for `n`, `convolve` (the body of `eval_poly` and `eval_poly_short`) leaves at every position `i` a number congruent modulo 65535 to the sum of the logarithms of `i ^ j` over the erased `j` other than `i` | `convolve_sums_logarithms` | Safety |
| The schedule of the formal derivative works coefficient by coefficient. On up to 65536 shards of one element each, `formal_derivative` leaves in shard `k` the input `k` plus the inputs `k + 2^b` over the clear bits `b` of `k` with `k + 2^b` below the shard count. In the basis of the additive FFT the sum over the clear bits is coefficient `k` of the derivative, so the schedule leaves the polynomial plus its derivative, not the derivative alone. The two agree wherever the polynomial vanishes, which is where the decoders read the result | `formal_derivative_is_coefficientwise` | Safety |
| Passed to `mul` as a logarithm, where `0` and `65535` both name one, the number that `convolve` leaves (`convolve_sums_logarithms`) multiplies by the product of `i ^ j`, the difference of the points `i` and `j`, over the erased `j` other than `i`: the value of the erasure locator at a position that is not erased, and of its derivative at an erased one. `GF_MODULUS` minus that number divides by it. These are the two multiplications of the decoders | `locator_multiplies` | Safety |
| The high-rate encoder evaluates the codeword polynomial. For counts that `HighRate::supports` accepts (both at least one, and `chunk_size + original_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < recovery_count <= chunk_size`), let `size` be `chunk_size + original_count` rounded up to a power of two. The codeword polynomial is the polynomial of degree below `size - chunk_size` whose value at the point `chunk_size + j` is original `j` and which is zero at the points from `chunk_size + original_count` up to `size`. For every list of `size - chunk_size` coefficients in the novel basis with those values, `encode_high` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `i`, whatever the work buffer holds after the originals. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique` of `HighCodeword.lean`), so the claim is not vacuous and names one codeword | `encode_high_evaluates_codeword_polynomial` | Safety |
| The high-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_high_is_linear` | Safety |
| MDS recovery for the high rate, on one element per shard. Take the codeword of `encode_high_evaluates_codeword_polynomial` with the recovery elements `encode_high` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms computed as `rate_high::eval_erasures` does (the indicator of the erased positions, which are the missing shards and the padding between `recovery_count` and `chunk_size`, and `convolve` with the kernel generated for `size` positions), `decode_high` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_high_restores_erasures` | Safety |
| The low-rate encoder evaluates the codeword polynomial. For counts that `LowRate::supports` accepts (both at least one, and `chunk_size + recovery_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < original_count <= chunk_size`), the codeword polynomial is the polynomial of degree below `chunk_size` whose value at the point `j` is original `j` and which is zero at the points from `original_count` up to `chunk_size`. For every list of `chunk_size` coefficients in the novel basis with those values, `encode_low` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `chunk_size + i`. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique`), so the claim is not vacuous and names one codeword | `encode_low_evaluates_codeword_polynomial` | Safety |
| The low-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_low_is_linear` | Safety |
| MDS recovery for the low rate, on one element per shard. Take the codeword of `encode_low_evaluates_codeword_polynomial` with the recovery elements `encode_low` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms computed as `rate_low::with_erasures` does (`locator_direct` for a domain of at most 32 positions, else the indicator of the known positions, `convolve` with the generated kernel and `negate_logs`), `decode_low` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_low_restores_erasures` | Safety |

Every claim of this target is safety: the field, table, transform, linearity and layout claims
state values, and so do the MDS claims `decode_high_restores_erasures` and
`decode_low_restores_erasures`. Those two promise that the decoder's work buffer holds each
erased shard afterwards, but `decode_high` and `decode_low` return nothing and have no error
path, so the claims constrain values and promise no successful result.

## The field, assumed nowhere

The claims about the basis, the tables, `mul` and inverses (`cantor_basis_is_independent`,
`exp_is_power_of_x`, `log_inverts_exp`, `exp_inverts_log`, `mul_is_polynomial_mul` and
`nonzero_has_inverse`) say that production's tables and `mul` are
the field of 65536 elements, written in the Cantor basis. No claim assumes that `GF_POLYNOMIAL`
is irreducible or that `x` is primitive: `exp_is_power_of_x` and `log_inverts_exp` prove the
second, and with `mul_is_polynomial_mul` and `nonzero_has_inverse` it gives the first.

## How the proofs go

The claims quantify over every input: 2^16 elements and logarithms, and every chunk of 64 bytes.
The tables have 2^16 entries, so the proofs do not evaluate them. Lean proves loop invariants of
the extracted generators against the algebraic definition:

- [`Clone.lean`](lean/CommonwareReedSolomon/Clone.lean): a claim copies a vector of its input with
  `clone` before handing it to production, which takes it by value; this file proves that the
  copy is the vector, so every proof starts from the claim's input as it is.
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
  [`Chunk.lean`](lean/CommonwareReedSolomon/Chunk.lean) prove the claims about the basis, the
  tables, `mul`, `add_mod` and `sub_mod`, and the `Scalar` lookups and chunk primitives.
- [`Algebra.lean`](lean/CommonwareReedSolomon/Algebra.lean) defines the product `gmul` of two
  elements in Cantor coordinates and proves the field laws, that production's `mul` is `gmul` by
  the element with the given logarithm, and that `y^2 + y` is `y >> 1`, from
  `cantor_basis_is_cantor` and linearity. [`GF.lean`](lean/CommonwareReedSolomon/GF.lean)
  packages the laws as a Mathlib `Field` for later layers; no claim uses it.
- [`Subspace.lean`](lean/CommonwareReedSolomon/Subspace.lean) proves
  `subspace_polynomial_is_shift` by induction on `m`: the span of `m + 1` basis elements is two
  cosets of the span of `m`, so `W_(m+1)(x) = W_m(x) W_m(x + b_m) = W_m(x)^2 + W_m(x)`.
- [`Skew.lean`](lean/CommonwareReedSolomon/Skew.lean) proves `skew_holds_shifted_offsets` from
  loop invariants of `fill_skew`: at layer `m` the generator's working array holds
  `1 << (i + 1 - m)` at index `i >= m`, and different layers write different entries.
- [`Transform.lean`](lean/CommonwareReedSolomon/Transform.lean) proves the transform claims for
  the generic schedule of `engine/transform.rs` on the shards of `formal/environment/model/elements.rs`:
  [`Novel.lean`](lean/CommonwareReedSolomon/Novel.lean) gives the butterfly identities of the
  basis, `skew_holds_shifted_offsets` gives the coefficient of each block, and the loop invariant
  of a pass is that every block of the current size that starts below `truncated_size` holds the
  coefficients, on its own points, of the polynomial of the whole block (for `ifft`: of the
  polynomial with the block's input values, with blocks from `truncated_size` on still zero).
  `fft.spec` and `ifft.spec` are the statements for later layers, and `ifft_fft`, `fft_ifft`
  that the two are inverse.
  [`TransformClaims.lean`](lean/CommonwareReedSolomon/TransformClaims.lean) relates the
  reference `novel_basis_eval` to `novEval` and proves `fft_evaluates_novel_basis`, and proves
  `ifft_interpolates_novel_basis` from `ifft.spec`, `fft.spec` and `fft_ifft`.
- [`Fwht.lean`](lean/CommonwareReedSolomon/Fwht.lean) proves `convolve_sums_logarithms` and
  `locator_multiplies`. Loop invariants show that `fwht` on `2^k` entries, read modulo 65535,
  is the schedule of layers that [`Walsh.lean`](lean/CommonwareReedSolomon/Walsh.lean) proves
  equal to the Walsh-Hadamard transform when the entries from `m_truncated` on are zero, that
  `scale` multiplies entry by entry, and that `fill_log_walsh` writes `2^(16-k)` times the
  transform of the logarithm table with zero at zero (`rotate_right` by `k` divides by `2^k`
  modulo 65535). [`Locator.lean`](lean/CommonwareReedSolomon/Locator.lean) turns the pipeline
  into the XOR-convolution with the logarithms, and
  [`LocatorField.lean`](lean/CommonwareReedSolomon/LocatorField.lean) turns a sum of logarithms
  into a product in the field, and relates it to the locator polynomial and its derivative.
- [`Derivative.lean`](lean/CommonwareReedSolomon/Derivative.lean) proves
  `formal_derivative_is_coefficientwise` for the generic schedule of `engine/transform.rs` on
  the shards of `formal/environment/model/elements.rs`. The invariant is the state after passes `1..=m` of
  the reference schedule: coefficient `k` has received the clear bits `b` with
  `k / 2^b < m / 2^b`. A leaf of four shards runs three passes at once, and `i & !(i - 1)` is the
  lowest set bit of `i`. With
  [`NovelDerivative.lean`](lean/CommonwareReedSolomon/NovelDerivative.lean) the result is the
  polynomial plus its derivative (`nov_derivative_add`), and the derivative at a root
  (`novEval_derivative_at_root`). `formal_derivative.spec_from` covers a start at any multiple
  of four, given that the shards hold the state after the passes below it.
- [`LowBase.lean`](lean/CommonwareReedSolomon/LowBase.lean) specifies the work buffer of
  `formal/environment/model/rate.rs` (zero, clear, multiply, copy and the transforms on one element per
  shard), the received flags and `next_power_of_two`.
  [`EncodeLow.lean`](lean/CommonwareReedSolomon/EncodeLow.lean) proves
  `encode_low_evaluates_codeword_polynomial` and `encode_low_is_linear`: `encode_low.spec`
  follows the schedule (one IFFT at offset zero, copies of the coefficients, one FFT per chunk at
  the chunk's offset), and `encode_low.spec_polynomial` states the result for the polynomial
  itself. Linearity follows from the uniqueness of interpolation.
- [`LocatorLow.lean`](lean/CommonwareReedSolomon/LocatorLow.lean) proves that both paths of the
  low-rate erasure locator leave the logarithm of the product of `i ^ j` over the erased
  positions `j` other than `i`, where the erased positions are all those of the transform that
  are not known. Production sums the logarithms over the known positions and negates:
  the product of `i ^ j` over all other points `j` of a subspace is the derivative of its
  subspace polynomial, which is one (`locProd_range`, `locProd_compl`).
- [`DecodeLow.lean`](lean/CommonwareReedSolomon/DecodeLow.lean) proves
  `decode_low_restores_erasures`. With `f` the codeword polynomial and `e` the locator of the
  erased positions, the scaled shards and the zeros are the values of `f e` at every point of the
  transform: the padding of the originals is known and `f` vanishes there, and every other zeroed
  position is erased. The degree of `f e` is below the transform size because at least
  `original_count` positions are received (`decode_degree`), so the IFFT returns its
  coefficients, the formal derivative and the FFT give `f e'` at the erased positions
  (`decode_transform`), and the last multiplication divides by `e'` (`decode_low.spec`).
- [`HighCodeword.lean`](lean/CommonwareReedSolomon/HighCodeword.lean) is the mathematics of the
  high rate: the codeword polynomial exists and is unique (`IsCodeword`, `codeword_exists`,
  `codeword_unique`). On each chunk of `chunk_size` points a polynomial agrees with one of
  `chunk_size` coefficients, and the sum of these coefficients over all chunks is the top chunk
  of the polynomial's coefficients ([`HighRate.lean`](lean/CommonwareReedSolomon/HighRate.lean)).
  The codeword polynomial has degree below the last chunk, so its coefficients on the recovery
  chunk are the XOR of its coefficients on the chunks of originals (`encode_math`).
  `decode_math` is the value the decoder's transforms leave at an erased point.
- [`EncodeHigh.lean`](lean/CommonwareReedSolomon/EncodeHigh.lean) specifies the work buffer of
  `formal/environment/model/rate.rs` and `next_power_of_two`, and proves
  `encode_high_evaluates_codeword_polynomial` and `encode_high_is_linear`: `encode_high.spec`
  follows the schedule (one IFFT per chunk of originals at the chunk's points, XORed into the
  first chunk, and one FFT at the recovery points). Linearity follows from the uniqueness of
  the codeword polynomial.
- [`DecodeHigh.lean`](lean/CommonwareReedSolomon/DecodeHigh.lean) proves
  `decode_high_restores_erasures`. `locator_high_sum` says that the decoder's pipeline leaves
  the logarithm of the product of `i ^ j` over the erased positions `j` other than `i`. With `f`
  the codeword polynomial and `e` the locator of the erased positions, the scaled shards and the
  zeros are the values of `f e` at every point of the transform: the padding of the recovery
  chunk is erased, and `f` vanishes from the end of the originals on. At most `chunk_size`
  positions are erased when `original_count` shards are received, so the degree of `f e` is
  below the transform size, the IFFT returns its coefficients, the formal derivative and the FFT
  give `f e'` at the erased positions (`decode_domain.spec`), and the last multiplication
  divides by `e'` (`decode_high.spec`).

## Production's tables and engines

The extraction covers `field.rs`, not the glue around it. The tests in
[`formal/tests.rs`](../../cryptography/src/reed_solomon/formal/tests.rs) run every claim on production's functions, on edge
values, random values and inputs chosen by `minifuzz`, and check that the public `Scalar` engine
multiplies chunks as `mul16_chunk` does. `skew_table_holds_shifted_offsets` checks every entry
of the lazily initialized skew table against `skew_holds_shifted_offsets`, which is proved for
`new_skew`, the function that fills it. These are tests, not proofs. Existing tests tie
the rest of production to the proved functions:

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
| The public low-rate encoder and decoder (`rate/rate_low.rs`, `wrappers.rs`, `plan.rs`). | `encode_low_evaluates_codeword_polynomial`, `encode_low_is_linear` and `decode_low_restores_erasures` are proved for the schedules of `rate/schedule.rs` on one element per shard. Not proved, only tested (`rates_agree_on_elements_and_shards`, `rates_agree_on_the_whole_field`): that `EngineWork` does to each element of the chunks what the model does, the shard layout of `EncoderWork` and `DecoderWork` (last-chunk encoding, the reset of the buffers to the work counts that the claims take from the same functions of `rate/schedule.rs`, the early return when every original is received, the `NotEnoughShards` check), `with_erasures` and `eval_locator` with the kernel statics (the claim's `erasures_low` restates their choice of path and passes all the entries of the buffer, of which the decoder reads those below the domain end), a `Plan` as the source of the logarithms, the choice of rate by `DefaultRate`, and position independence of the encoding on chunks. `decode_low_restores_erasures` puts no shard in the padding positions and lets the flags there be anything, as the schedule does not read them. |
| The public high-rate encoder and decoder (`rate/rate_high.rs`, `wrappers.rs`, `plan.rs`). | `encode_high_evaluates_codeword_polynomial`, `encode_high_is_linear` and `decode_high_restores_erasures` are proved for the schedules of `rate/schedule.rs` on one element per shard. Not proved, only tested (`rates_agree_on_elements_and_shards`, `rates_agree_on_the_whole_field`): that `EngineWork` does to each element of the chunks what the model does, the shard layout of `EncoderWork` and `DecoderWork` (last-chunk encoding, the reset of the buffers to the work counts that the claims take from the same functions of `rate/schedule.rs`, the `NotEnoughShards` check), `eval_erasures` with `eval_locator` and the kernel statics (`decode_high_restores_erasures` calls the same extracted `indicator_high` and `convolve` itself, on the kernel that `new_log_walsh` builds), a `Plan` as the source of the logarithms, the choice of rate by `DefaultRate`, and position independence of the encoding on chunks. `encode_high_evaluates_codeword_polynomial` states the codeword through its polynomial: that every list of originals has one is a Lean theorem, not a Rust claim. `decode_high_restores_erasures` also holds when every original is received, where production returns early without decoding. It reads the flags as the schedule does: only those of shard positions matter. |
| `rate::eval_locator`, `Engine::eval_poly`, `utils::eval_poly_short` and the Walsh tables behind statics. | Glue around `convolve_sums_logarithms`: `eval_locator` picks `eval_poly` for 65536 positions and `eval_poly_short` otherwise, and each calls `convolve` with the kernel that `tables.rs` builds once with `fill_log_walsh`. The tests `walsh_kernels_are_generated` and `convolve_is_eval_poly` cover it. For the low rate, `decode_low_restores_erasures` covers how the decoder fills the indicator and negates the result (`indicator_low`, `negate_logs`) and how it sums directly on small domains (`locator_direct`); `eval_walsh` and `eval_direct` call these. For the high rate, `decode_high_restores_erasures` covers how the decoder fills the indicator (`indicator_high`, which `eval_erasures` calls); it never sums directly. |
| The `Mul128` and GFNI tables. | No claim. |
| `formal_derivative` on chunks and its AVX-512 leaf. | `formal_derivative_is_coefficientwise` is proved for the schedule of `engine/transform.rs` on one element per shard, started at zero. That the engines' chunks do to each of their elements what that model does is tested by `formal_derivative_agrees_on_elements_and_chunks`, not proved. With AVX-512 a leaf of sixteen shards, not extracted, runs the first passes and the proved schedule starts after them: `reed_solomon::fuzz` compares it with the reference passes, and `formal_derivative.spec_from` in Lean states what the schedule needs from it. |
| The schedules of the encoders and decoders (`rate/schedule.rs`) on chunks. | `encode_high`, `encode_low`, `decode_high`, `decode_low` and the erasure indicators are generic over the trait `Work` of operations on shard indices and are extracted. `rate/engine_work.rs` implements the trait with an `Engine` on chunks and `formal/environment/model/rate.rs` with the schedules of `engine/transform.rs` on one element per shard. The claims run only the second; the tests `rates_agree_on_elements_and_shards` and `rates_agree_on_the_whole_field` compare that model with the public encoders and decoders of both rates. |
| The transforms on chunks, and the schedule of `Naive`. | `fft_evaluates_novel_basis` and `ifft_interpolates_novel_basis` are proved for the schedule of `Scalar` (`transform::fft` and `transform::ifft`) on one element per shard. That the chunks of `Scalar` do to each of their elements what that model does is tested by `transforms_agree_on_elements_and_chunks`, not proved; `chunk_mul_is_elementwise` and `chunk_mul_add_is_elementwise` prove it for the two multiplying primitives only. The radix-2 schedule of `Naive` (`fft_radix2`, `ifft_radix2`) is extracted and has no claim: the same test compares it with the chunks of `Naive`. `Engine::fft` does not require `skew_delta` to be a multiple of `size`; the transform claims do, and say nothing about other offsets. |
| `ShardsRefMut`, `utils::xor`, the engines' implementations of the traits of `engine/transform.rs` on chunks, and the AVX-512 leaf of `formal_derivative`. | They iterate over slices of chunks through iterators and split borrows, which Aeneas does not translate as written. |
| The `Avx2`, `Avx512` and `Neon` engines. | Unsafe intrinsics cannot be extracted. The differential tests above compare them with `Naive`. |
| The lazily initialized statics of `tables.rs` and the loop of `initialize_mul16` over all multipliers. | Glue around the proved builders `new_exp_log`, `new_skew`, `new_log_walsh` and `mul16_entry`, which the statics call; tested. |

## Running it

`bash verification/reed_solomon/check.sh` runs the Rust tests of the formal module, builds the
crate, and then runs `verification/prove.sh reed_solomon`. `FAST=1` skips the Rust; arguments
name Lean targets to build. The fuzz targets `reed_solomon_engine` and `reed_solomon_rate` of
`cryptography/fuzz` run the claims beyond the tests. A new worktree can copy `lean/.lake` from another target to avoid
building Mathlib and Aeneas again.
