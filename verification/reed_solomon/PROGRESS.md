# Progress

One paragraph per fully proved layer.

## Layer 1: subspace polynomials and the skew table

Claims added: `subspace_polynomial_is_shift` (README P10) and `skew_holds_shifted_offsets`
(README P11), both proved for every input. The body of `tables::initialize_skew` moved to
`engine/field.rs` as `fill_skew` (with `fill_skew_basis`, `fill_skew_layer`,
`advance_skew_basis` and `fill_skew_logarithms`, one loop nest each); `tables.rs` keeps the
static and calls it. New Lean modules: `Algebra.lean` (the product `gmul` on Cantor coordinates,
the field laws, the bridge from production's `mul`, `y^2 + y = y >> 1`, products of many
elements), `Subspace.lean` (`W_m(x) = x >> m` and P10), `Skew.lean` (loop invariants of
`fill_skew` and P11) and `GF.lean` (a Mathlib `Field` instance on Cantor coordinates, used by no
claim). Validation run: `just test -p commonware-cryptography reed_solomon`, both clippy
invocations of the brief, `rustfmt --check` on the touched files, `cargo build --locked` of the
verification crate, `verification/extract.sh reed_solomon` and `lake build` with no error, no
warning, no `sorry` and `#check_claims` listing the claims of this layer.

## Lemma library: novel basis, derivative, erasure locator, high-rate chunks

No claim added: pure mathematics over Mathlib's `Polynomial` on `gf.GF`, for the transform,
encoder and decoder layers. `Novel.lean`: the points `w x`, the subspace polynomials `Wp m`
(monic, degree `2^m`, value `x >> m`, `Wp (m+1) = Wp m ^ 2 + Wp m`, derivative one), the basis
`Xb j`, polynomials `nov c n` in the basis (degree, existence and uniqueness of coefficients),
their values `novEval` and the butterfly identities, and that values at `n` points determine
`n` coefficients. `NovelDerivative.lean`: the derivative on coefficients (`derivCoeff`).
`ErasureLocator.lean`: the locator `loc E`, the decoding identity and interpolation.
`HighRate.lean`: a transform restricted to a chunk, and that the chunk coefficients sum to the
top chunk of coefficients. Validation run: `lake build` with no error, no warning, no `sorry`;
`#print axioms` on the main theorems lists only `propext`, `Classical.choice`, `Quot.sound`.

## Refactor: transform schedules extracted (no claim)

No claim added and nothing proved. `engine/transform.rs` (new) holds the schedules of the
`Scalar` and `Naive` transforms and of the portable formal derivative as generic functions over
the traits `ShardXor`, `Butterflies` and `Quads`, with the skew table as a parameter.
`engine_scalar.rs`, `engine_naive.rs` and `shards.rs` implement the traits on chunks,
`formal/environment/model/elements.rs` (new) on one element per shard with production's `mul`. `engine/fwht.rs` now
depends only on `field.rs` and holds `convolve`, the body of `eval_poly` and
`eval_poly_short`. The verification crate compiles the three files unchanged; `Gen` contains
`engine.transform.*`, `engine.fwht.*` and `formal.environment.model.*`. Tests added:
`transforms_agree_on_elements_and_chunks`, `formal_derivative_agrees_on_elements_and_chunks`,
`convolve_is_eval_poly`. Validation run: `just test -p commonware-cryptography reed_solomon`,
`just check-stability -p commonware-cryptography`, both clippy invocations of the brief,
`rustfmt --check`, `cargo build --locked` of the verification crate,
`verification/extract.sh reed_solomon` and `lake build` with no error, no warning and no
`sorry`. Benchmarks: the `reed_solomon` bench built from the commit before the refactor and
from the refactored tree, run alternately, agree within 1% on the minimum of three to five runs
for the `naive`, `scalar` and `neon` engine benches and for the encoder, decoder and rate
benches sampled, at 1024-byte and at 64-byte shards.

## Walsh transform, kernels and the logarithm of the erasure locator

Claims added: `convolve_sums_logarithms` (P13) and `locator_multiplies` (P16), proved in
`Fwht.lean`. The bodies of `initialize_log_walsh` and `initialize_short_log_walsh` moved to
`engine/fwht.rs` as `fill_log_walsh` (helpers `copy_logarithms`, `rotate_entries`, `log2`),
which `tables.rs` calls behind its statics. Reference functions `indicator`, `logarithm_sum`
and `locator_product`; harness `log_walsh`. Program specifications in `Fwht.lean`:
`transform.spec_schedule` and `transform.spec` (`fwht` is `walsh.fwhtFrom`, and `walsh.wht`
when the tail is zero), `mul_mod.spec`, `scale.spec`, `convolve.spec` (`locator.convolve`),
`fill_log_walsh.spec` (kernel `j` is `2^(16-k) * wht k (logZ log) j`) and `convolve_locator`.
Not extracted: `rate::eval_locator`, the statics and how the decoders fill the indicator.
Tests added: `walsh_kernels_are_generated`, `locator_is_computed_through_logarithms` and the
two claims in `claims_hold_minifuzz`. Validation run: `just test -p commonware-cryptography
reed_solomon`, both clippy invocations of the brief, `rustfmt --check`, `cargo build --locked`
of the verification crate, `verification/extract.sh reed_solomon` and `lake build` of
`Fwht` and `Holds` with no error, no warning and no `sorry`; `#print axioms` on the two claim
theorems lists only `propext`, `Classical.choice`, `Quot.sound`.

## Layer: formal derivative schedule (P14)

Claim added: `formal_derivative_is_coefficientwise` (reference `derivative_coefficient`). It is
stated on production's `transform::formal_derivative`, extracted unchanged, run on
`formal::environment::model::Elements` from start 0 on up to 65536 shards: shard `k` ends as input `k` plus
the inputs `k + 2^b` over the clear bits `b` of `k` with `k + 2^b` below the shard count. The
schedule XORs in place, so this is the polynomial plus its derivative in the basis of the
additive FFT (`c k + derivCoeff c n k`), not the derivative alone; the two agree at the roots of
the polynomial, where the decoders use the result. `Derivative.lean` proves it:
`partialDeriv` is the state after passes `1..=m`, `partialDeriv_succ` one pass,
`partialDeriv_leaf` the three passes of a leaf of four shards, `lowest_bit` that
`i & !(i - 1)` is the lowest set bit, then specs of `xor_range`, `xor_within`, `xor_leaf`,
`derivative_pass`, `derivative_blocks`, `derivative_passes` and `formal_derivative.spec`
(start 0) and `formal_derivative.spec_from` (start any multiple of four, given the state after
the passes below it). Corollaries `nov_derivative_add`, `novEval_derivative_add` and
`novEval_derivative_at_root` give the polynomial statements for any shard count up to 65536.
Not proved: the AVX-512 leaf of sixteen shards and the engines' chunk implementations of
`ShardXor` (tested). Validation run: `just test -p commonware-cryptography reed_solomon`
(with the new test `formal_derivative_is_coefficientwise` and `claims_hold_minifuzz`), both
clippy invocations of the brief, `rustfmt --check` on the touched files,
`cargo build --locked` of the verification crate, `verification/extract.sh reed_solomon`, and
`lake build` with no error, no warning and no `sorry`; `#print axioms` on the claim lists only
`propext`, `Classical.choice` and `Quot.sound`.

## Layer: the transforms evaluate and interpolate (P12)

Claims added: `fft_evaluates_novel_basis` and `ifft_interpolates_novel_basis` (references
`novel_basis_term`, `novel_basis_eval`, `transform_fits`, `is_zero`; harness `copy_block`). They
are stated on production's `transform::fft` and `transform::ifft`, the schedule of the `Scalar`
engine with two layers per pass, the odd last layer, truncation and the `GF_MODULUS`
coefficients, extracted unchanged and run on `formal::environment::model::Elements` with the tables of
`fill_exp_log` and `fill_skew`. Preconditions: `size` a power of two up to 65536,
`truncated_size <= size`, the block inside the shards, `skew_delta` a multiple of `size` and
`skew_delta + size <= 65536`; for `ifft` also that the inputs from `truncated_size` on are
zero. `Transform.lean` proves the specifications `fft.spec` and `ifft.spec`: specs of the
three butterflies and of `xor_within` in field terms, `fft_layer_block` and
`ifft_layer_block` (one layer on one block, from the butterfly identities of `Novel.lean`),
`fft_quad_block` and `ifft_quad_block` (two layers on four quarters), `skew_coef` (the
coefficient of a block from P11, zero for `GF_MODULUS`), and loop invariants over blocks: for
`fft`, every block of the current size that starts below `truncated_size` holds the
coefficients of the input polynomial on its own points; for `ifft`, every block holds the
coefficients of the polynomial with its input values, and blocks that start at or after
`truncated_size` are still zero. `ifft_unique`, `ifft_fft` and `fft_ifft` state that the
transforms are inverse. `TransformClaims.lean` proves the claims. Not proved: the radix-2
schedule of `Naive` and the engines' chunk implementations of the traits (tested by
`transforms_agree_on_elements_and_chunks`). Tests added: `transforms_evaluate_and_interpolate`
and the two claims in `claims_hold_minifuzz`. Validation run: `just test -p
commonware-cryptography reed_solomon`, both clippy invocations of the brief, `rustfmt --check`
on the touched files, `cargo build --locked` of the verification crate,
`verification/extract.sh reed_solomon` and `lake build` with no error, no warning and no
`sorry`; `#print axioms` on the two specifications and the two claims lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Refactor: rate schedules extracted (no claim)

No claim added and nothing proved. `rate/schedule.rs` (new, imports only `engine/field.rs`)
holds the schedules of both rates as functions generic over the traits `Work` (shards by
index: `zero`, `clear`, `mul`, `xor_within`, `copy_within`, `fft`, `ifft`,
`formal_derivative`, `shard_count`) and `Received`: `encode_high`, `encode_low`,
`decode_high`, `decode_low`, the erasure indicators `indicator_high` and `indicator_low`,
`negate_logs` and `locator_direct`, with `next_power_of_two` as a loop.
`rate/engine_work.rs` (new) implements `Work` for an engine with its `ShardsRefMut` and
`Received` for `FixedBitSet`; the encoders, the decoders, `eval_erasures`, `eval_walsh` and
`eval_direct` call the schedules. `formal/environment/model/rate.rs` (new) implements the traits on one
element per shard with the schedules of `engine/transform.rs`, and composes the indicators
with `fwht::convolve` as `rate::eval_locator` does. The verification crate compiles
`rate/schedule.rs` unchanged; `Gen` contains `rate.schedule.*` and `formal.model_rate.*`.
Tests added: `rate_schedules::rates_agree_on_elements_and_shards` and
`rate_schedules::rates_agree_on_the_whole_field` (public encoders and decoders of both rates
with `DefaultEngine`, `Scalar` and `Naive` against the model, element by element, and the
model's locators against production's). Validation run:
`just test -p commonware-cryptography reed_solomon`,
`just check-stability -p commonware-cryptography`, both clippy invocations of the brief,
`rustfmt --check` on the touched files, `cargo build --locked` of the verification crate,
`verification/extract.sh reed_solomon` and `lake build` with no error, no warning and no
`sorry`. Benchmarks: the `reed_solomon` bench built from a copy of the tree before and after
the refactor, run alternately, minimum of four runs: the encoder, decoder and rate benches for
the default, `Scalar` and `Naive` engines differ by -2.7% to +1.7% at 1024-byte shards and by
-1.1% to +1.5% at 64-byte shards (63 benches each).

## Layer: the low-rate encoder and decoder (P20 to P22)

Claims added and proved: `encode_low_evaluates_codeword_polynomial` (P20),
`encode_low_is_linear` (P21) and `decode_low_restores_erasures` (P22, MDS recovery), all for
production's schedules `encode_low`, `decode_low`, `indicator_low`, `negate_logs` and
`locator_direct` of `rate/schedule.rs`, extracted unchanged and run on `ElementWork` and
`Flags` of `formal/environment/model/rate.rs` with tables, skew table and Walsh kernel from production's
generators. No production function, trait or model item changed. Reference definitions
(`formal/environment/model/reference.rs`): `low_chunk`, `low_size`, `low_encoder_work_count`,
`is_codeword_polynomial_low`, `received_count_low`. Harness (`formal/environment/harness.rs`):
`xor_elements_low`, `place_received_low`, `erasures_low` (the path choice of
`rate_low::with_erasures`: `locator_direct` for a domain of at most 32 positions, else
`locator_low` on the kernel of `fill_log_walsh`). Lean: `LowBase.lean` (specifications of the
work buffer, the flags and `next_power_of_two`), `EncodeLow.lean` (`encode_low.spec`,
`encode_low.spec_polynomial`, `codeword_exists`, `codeword_unique`, the two encoder claims),
`LocatorLow.lean` (`locProd_range`, `locProd_compl`, `locator_low.spec`,
`locator_direct.spec`: the negated sum of logarithms over the known positions is the logarithm
of the locator of the complement in the transform's subspace), `DecodeLow.lean`
(`decode_degree`, `decode_transform`, `decode_domain.spec`, `decode_low.spec`, the decoder
claim). The decoder claim covers every supported pair of counts, every received set with at
least `original_count` members, both values of `compute_recovery`, any contents of the missing
work positions and both locator paths. Not proved: the link from the element model to the public
`LowRateEncoder` and `LowRateDecoder` (`EngineWork`, `EncoderWork`, `DecoderWork`,
`with_erasures`, `eval_locator`, `Plan`), which the tests of `rate_schedules` cover. Tests
added: `low_rate_claims::{layout_is_production_layout,
encoder_evaluates_the_codeword_polynomial_and_is_linear, decoder_restores_erasures}` and the
three claims in `claims_hold_minifuzz` (up to 12 originals and 24 recovery shards, so both
locator paths run). Validation run: `just test -p commonware-cryptography reed_solomon`,
`cargo clippy -p commonware-cryptography --lib --tests --no-default-features`,
`rustfmt --check` on the lines of this layer, `cargo build --locked` of the verification
crate, `verification/extract.sh reed_solomon` and `lake build`: every module, `Holds.lean`
included, builds with no error, no warning and no `sorry`, and `#print axioms` on the three
`.holds` theorems lists only `propext`, `Classical.choice` and `Quot.sound`. Run again once
the high-rate layer beside this one had landed: `cargo clippy --all-targets --all-features`
clean, a second extraction leaves `Gen` unchanged, and the full `lake build` passes with the
root `#check_claims` on all 27 claims.

## Layer: the high-rate encoder and decoder (P17 to P19)

Claims added: `encode_high_evaluates_codeword_polynomial` (P17), `encode_high_is_linear` (P18)
and `decode_high_restores_erasures` (P19), stated over production's `encode_high`,
`decode_high` and `indicator_high` of `rate/schedule.rs`, extracted unchanged and run on
`ElementWork` and `Flags` of `formal/environment/model/rate.rs` with tables, skew table and Walsh kernel
from production's generators. No production function, trait or model item changed. Reference
definitions (`formal/environment/model/reference.rs`): `high_chunk`, `high_size`, `high_encoder_work_count`,
`is_codeword_polynomial_high`, `received_count_high`. Harness (`formal/environment/harness.rs`):
`xor_elements_high`, `place_received_high`. Lean: `HighCodeword.lean` (`IsCodeword`,
`codeword_exists`, `codeword_unique`, `encode_math`, `decode_math`), `EncodeHigh.lean`
(specifications of the work buffer and of `next_power_of_two`, `encode_high.spec`, the two
encoder claims), `DecodeHigh.lean` (`locator_high.spec`, `decode_domain.spec`,
`decode_high.spec`, the decoder claim). The codeword polynomial has degree below
`size - chunk_size`, with `size` the number of decoding points, takes the originals at the
points from `chunk_size` on and zero at the remaining points below `size`; the encoder claim
quantifies over its coefficients in the novel basis, and Lean proves that every list of
originals has exactly one. The decoder claim covers every supported pair of counts, every
received set with at least `original_count` members, both values of `compute_recovery` and any
contents of the missing work positions and of the encoder's padding. The high rate has one
locator path (the Walsh pipeline); `locator_direct` is low rate only. Not proved: the link
from the element model to the public `HighRateEncoder` and `HighRateDecoder` (`EngineWork`,
`EncoderWork`, `DecoderWork`, `eval_erasures` with `eval_locator` and its statics, `Plan`),
which the tests of `rate_schedules` cover. Tests added:
`high_rate_claims::{layout_is_production_layout,
encoder_evaluates_the_codeword_polynomial_and_is_linear, decoder_restores_erasures}` and the
three claims in `claims_hold_minifuzz` (up to 12 originals and 8 recovery shards). Validation
run: `just test -p commonware-cryptography reed_solomon`, both clippy invocations of the brief,
`rustfmt --check` on the touched files, `cargo build --locked` of the verification crate,
`verification/extract.sh reed_solomon` and `lake build` with no error, no warning and no
`sorry`: `#check_claims` passes with 27 claims, and `#print axioms` on the three theorems
lists only `propext`, `Classical.choice` and `Quot.sound`.
