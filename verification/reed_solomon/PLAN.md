# Plan for the remaining layers

Nothing in this file is proved. It records the route from the field layer of the
[README](README.md) to the codec's guarantees, so that each layer can be added as claims of
`formal/claims.rs`. Each mathematical statement below must be confirmed by the first lemma of its
layer before anything builds on it.

## Target claims

1. Systematic: the codeword is the original shards followed by the recovery shards. The encoder
   returns only recovery shards, so this holds by the shape of the API once a codeword is defined.
2. MDS recovery: for every supported `(original_count, recovery_count)` and every set of at least
   `original_count` positions of an honest codeword, the decoder restores every original shard,
   and every recovery shard when asked.
3. Linearity: encoding the XOR of two inputs gives the XOR of the encodings.
4. Position independence: the encoding of element `i` of every shard depends only on element `i`
   of the original shards, so encoding commutes with splitting shards at 64-byte boundaries.

State 2 over one element per shard (a codeword of field elements) and reduce shards to elements
with 4.

## Layers

| Layer | Production code | Statement to prove |
| --- | --- | --- |
| Field (done) | `engine/field.rs` | README, P1 to P9. |
| Subspace polynomials (done) | `CANTOR_BASIS`, `mul` | README, P10. Let `W_m(x)` be the product of `x + u` over the `2^m` elements `u` of the span of the first `m` basis elements. P2 gives `W_(m+1) = W_m^2 + W_m` and, by induction, `W_m(x) = x >> m` on Cantor coordinates: `W_m` is XOR-linear, `W_m` of basis element `m` is one, and its derivative is one. A reference `subspace_polynomial(m, x)` in Rust makes this a claim. |
| Skew table (done) | `field::fill_skew` | README, P11. Entry `j + 2^m - 1`, for `j` a multiple of `2^(m+1)`, is `log[j >> m]`: the logarithm of `W_m` at the point `j`, with `GF_MODULUS` for zero. The test `skew_table_holds_shifted_offsets` checks all 65535 entries, so a proof adds only the generator's loop invariants. |
| Transforms | `Scalar::{fft_private, ifft_private}` (and `Naive`) | With `X_j(x)` the product of `W_i(x) = x >> i` over the set bits `i` of `j`: `fft(data, pos, 2^k, 2^k, delta)` maps the coefficients of a polynomial in the basis `X_0 .. X_(2^k-1)` to its values at the points `delta .. delta + 2^k`, `ifft` inverts it, and the truncated forms agree with the full ones on their stated inputs and outputs. The two-layer butterflies of `Scalar` equal two radix-2 layers. |
| Encoders (done on the element model: README, P17 and P18 for the high rate, P20 and P21 for the low rate) | `HighRateEncoder::encode`, `LowRateEncoder::encode` | The originals and the recovery shards are the values, at their positions, of one polynomial of degree below the transform size minus the number of padding positions. Claims 1, 3 and 4 follow from the transforms being XOR-linear and elementwise. |
| Erasure locator (done: README, P13 and P16; `rate::eval_locator` and the statics stay glue) | `fwht::fwht`, `utils::eval_poly`, `eval_poly_short`, `rate::eval_locator`, `Plan` | `fwht` is the Walsh-Hadamard transform over the integers modulo 65535, with 0 and 65535 both standing for zero. Since 65536 is 1 modulo 65535, transform, pointwise product with the transform of `Log`, and transform again give, at position `i`, the sum of `log(i ^ j)` over erased `j != i`: the logarithm of the locator `e` at `i` for received `i`, and of its derivative for erased `i`. |
| Formal derivative (done on the element model) | `transform::formal_derivative` | README, P14. In the basis `X_j`, the derivative of `X_j` is the sum of `X_(j - 2^i)` over the set bits `i` of `j`, because each `W_i` has derivative one. The schedule XORs into the shards in place, so it leaves the polynomial plus its derivative: coefficient `k` plus the coefficients `k + 2^b` over the clear bits `b` of `k`. The fused blocks of four shards equal the reference passes. Open: the leaf of sixteen shards and the engines' chunks. |
| Decoders (done on the element model: README, P19 for the high rate, P22 for the low rate) | `HighRateDecoder::decode_impl`, `LowRateDecoder::decode_impl`, `DecoderWork` | With `f` the codeword polynomial and `e` the locator, the work buffer holds `f e` at received positions and zero elsewhere, `ifft`, the derivative schedule and `fft` give `f e + (f e)' = f e + f' e + f e'`, which is `f e'` at an erased position, where `e` vanishes, and the final multiplication by the inverse of `e'` restores `f` there. This needs the degree of `f e` below the transform size, which is where "at least `original_count` positions" enters. Claim 2. |
| Shard layout | `Shards::{insert, undo_last_chunk_encoding}`, `EncoderWork`, `DecoderWork`, `wrappers.rs` | A shard is its elements: whole chunks verbatim, a tail of `2 n` bytes as `n` low and `n` high bytes. With P8 and the XOR of chunks this reduces shards to elements. |

## Refactors the extraction needs

`field.rs` shows the pattern: move the loop bodies into a file without imports, as functions over
arrays and slices, and let the engines call them. Loops over ranges, `step_by` on a range,
`split_at_mut`, `copy_from_slice`, `min`, `max` and `From` conversions translate at the pinned
versions, so production keeps them.

- Loops. A function may hold several loops, nested or in sequence: `fwht` runs one loop nest and
  then another. What fails is joining loans where a loop starts. A loop in a `&self` method over
  a field that holds a shared borrow fails with "Joining region abstractions containing shared
  loans", and some joins of a shared and a mutable loan are not implemented
  (`InterpMatchCtxs.ml` line 420). The original body of `initialize_exp_log`, whose loop nests
  are separated by the writes `exp[0] = GF_MODULUS` and `log[0] = 0`, still fails
  (`Unimplemented`, `interp/Interp.ml` line 685), so `fill_exp_log` calls one function per loop
  nest.
- Statics (`LazyLock`, `OnceBox`), `Box<dyn Engine>`, `FixedBitSet` and the iterator adaptors
  `zip`, `iter_mut` and `enumerate` are outside the subset Aeneas translates. The split borrows
  of `ShardsRefMut` (`dist2_mut`, `dist4_mut`, `split_at_mut`, `flat2_mut`) translate and the
  result typechecks, although Aeneas logs "Could not find var for symbolic value" for
  `dist2_mut`; they are not extracted, because the chunk loops of the engines that use them go
  through `zip` and `iter_mut`. The transforms and the decoders can be made generic over a trait
  of butterflies on shard indices, which `ShardsRefMut` implements with chunks and the formal module with one
  element per shard; the schedules are then extracted unchanged and P8 connects the two
  instances.
  Done for the transforms, the formal derivative and the Walsh transform (not proved):
  `engine/transform.rs` holds the schedules of `Scalar` and `Naive` and of the portable
  formal derivative, generic over the traits `ShardXor`, `Butterflies` and `Quads`.
  `engine_scalar.rs`, `engine_naive.rs` and `shards.rs` implement them on chunks, and
  `formal/model/elements.rs` on one element per shard. `engine/fwht.rs` holds `fwht` and `convolve`, the
  body of `eval_poly` and `eval_poly_short`, with the kernel as a parameter. The SIMD engines
  keep their own schedules.
  Done for the encoders and decoders (not proved): `rate/schedule.rs` holds the schedules of
  both rates and the erasure indicators, generic over the traits `Work` (zero, multiply,
  XOR, copy, transform and differentiate shards by index) and `Received`.
  `rate/engine_work.rs` implements them with an `Engine` on `ShardsRefMut` and with
  `FixedBitSet`, and `formal/model/rate.rs` on one element per shard.
- A trait implementation whose method passes `self` to a generic function bounded by the same
  trait extracts to Lean definitions that refer to the instance before it is defined. `Quads`
  is a separate trait from `Butterflies` for that reason.
- `utils::xor` is on the hot path of the SIMD engines. Replacing its iterator loop by an index
  loop needs a benchmark first.
