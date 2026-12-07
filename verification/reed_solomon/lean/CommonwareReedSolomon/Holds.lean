import CommonwareVerification.Check
import CommonwareReedSolomon.Field
import CommonwareReedSolomon.Scalar
import CommonwareReedSolomon.Chunk
import CommonwareReedSolomon.Subspace
import CommonwareReedSolomon.Skew
import CommonwareReedSolomon.Fwht
import CommonwareReedSolomon.Derivative
import CommonwareReedSolomon.TransformClaims
import CommonwareReedSolomon.EncodeLow
import CommonwareReedSolomon.DecodeLow
import CommonwareReedSolomon.DecodeHigh

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the theorems `<claim>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std

namespace commonware_verification_reed_solomon.formal.claims
open commonware_verification_reed_solomon.field commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.chunk
open commonware_verification_reed_solomon.subspace commonware_verification_reed_solomon.skew

theorem cantor_basis_is_linear.holds : claim% cantor_basis_is_linear := by
  intros; apply cantor_basis_is_linear_true

theorem cantor_basis_is_independent.holds : claim% cantor_basis_is_independent := by
  intros; apply cantor_basis_is_independent_true

theorem cantor_basis_is_cantor.holds : claim% cantor_basis_is_cantor := by
  intros; apply cantor_basis_is_cantor_true

theorem exp_is_power_of_x.holds : claim% exp_is_power_of_x := by
  intros; apply exp_is_power_of_x_true

theorem log_inverts_exp.holds : claim% log_inverts_exp := by
  intros; apply log_inverts_exp_true

theorem exp_inverts_log.holds : claim% exp_inverts_log := by
  intros; apply exp_inverts_log_true

theorem mul_is_polynomial_mul.holds : claim% mul_is_polynomial_mul := by
  intros; apply mul_is_polynomial_mul_true

theorem nonzero_has_inverse.holds : claim% nonzero_has_inverse := by
  intros; apply nonzero_has_inverse_true

theorem mul_distributes_over_xor.holds : claim% mul_distributes_over_xor := by
  intros; apply mul_distributes_over_xor_true

theorem mul_adds_logarithms.holds : claim% mul_adds_logarithms := by
  intros; apply mul_adds_logarithms_true

theorem add_mod_and_sub_mod_are_modular.holds : claim% add_mod_and_sub_mod_are_modular := by
  intros; apply add_mod_and_sub_mod_are_modular_true

theorem mul16_is_mul.holds : claim% mul16_is_mul := by
  intros; apply mul16_is_mul_true

theorem chunk_mul_is_elementwise.holds : claim% chunk_mul_is_elementwise := by
  intros; apply chunk_mul_is_elementwise_true

theorem chunk_mul_add_is_elementwise.holds : claim% chunk_mul_add_is_elementwise := by
  intros; apply chunk_mul_add_is_elementwise_true

theorem subspace_polynomial_is_shift.holds : claim% subspace_polynomial_is_shift := by
  intros; apply subspace_polynomial_is_shift_true

theorem skew_holds_shifted_offsets.holds : claim% skew_holds_shifted_offsets := by
  intros; apply skew_holds_shifted_offsets_true

theorem formal_derivative_is_coefficientwise.holds :
    claim% formal_derivative_is_coefficientwise := by
  intros; apply derivative.formal_derivative_is_coefficientwise_true

theorem convolve_sums_logarithms.holds : claim% convolve_sums_logarithms := by
  intros; apply fwht.convolve_sums_logarithms_true

theorem locator_multiplies.holds : claim% locator_multiplies := by
  intros; apply fwht.locator_multiplies_true

theorem fft_evaluates_novel_basis.holds : claim% fft_evaluates_novel_basis := by
  intros; apply transform_claims.fft_evaluates_novel_basis_true

theorem ifft_interpolates_novel_basis.holds : claim% ifft_interpolates_novel_basis := by
  intros; apply transform_claims.ifft_interpolates_novel_basis_true

theorem encode_low_evaluates_codeword_polynomial.holds :
    claim% encode_low_evaluates_codeword_polynomial := by
  intros; apply low_encode.encode_low_evaluates_codeword_polynomial_true

theorem encode_low_is_linear.holds : claim% encode_low_is_linear := by
  intros; apply low_encode.encode_low_is_linear_true

theorem decode_low_restores_erasures.holds : claim% decode_low_restores_erasures := by
  intros; apply low_decode.decode_low_restores_erasures_true

theorem encode_high_evaluates_codeword_polynomial.holds :
    claim% encode_high_evaluates_codeword_polynomial := by
  intros; apply high_encode.encode_high_evaluates_codeword_polynomial_true

theorem encode_high_is_linear.holds : claim% encode_high_is_linear := by
  intros; apply high_encode.encode_high_is_linear_true

theorem decode_high_restores_erasures.holds : claim% decode_high_restores_erasures := by
  intros; apply high_decode.decode_high_restores_erasures_true

end commonware_verification_reed_solomon.formal.claims
