import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianData
import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

private theorem radianPhase_normSq (r : ℝ) : Complex.normSq (radianPhase r) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp only [radianPhase, Complex.norm_exp_I_mul_ofReal, one_pow]

private theorem diagonal_acceleration_normSq (k y c s : ℝ) :
    Complex.normSq
      (-((k ^ 2 + y ^ 2 : ℝ) : ℂ) * (c : ℂ) -
        2 * Complex.I * (k : ℂ) * (y : ℂ) * (s : ℂ)) =
      (k ^ 2 + y ^ 2) ^ 2 * c ^ 2 + 4 * y ^ 2 * k ^ 2 * s ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem offdiagonal_acceleration_normSq (k y s c : ℝ) :
    Complex.normSq
      (-((k ^ 2 + y ^ 2 : ℝ) : ℂ) * (s : ℂ) +
        2 * Complex.I * (k : ℂ) * (y : ℂ) * (c : ℂ)) =
      (k ^ 2 + y ^ 2) ^ 2 * s ^ 2 + 4 * y ^ 2 * k ^ 2 * c ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The full second angular differential has this exact entrywise Frobenius
square. Both phase-trigonometric interaction terms are included. -/
theorem unitary_radian_acceleration_frobenius_sq (A T B G x y z w : ℝ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (unitaryRadianAcceleration A T B G x y z w) ^ 2 =
      (((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2) *
          Real.cos T ^ 2 +
        4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) * Real.sin T ^ 2 +
        (((x + w) ^ 2 + y ^ 2) ^ 2 + ((x - w) ^ 2 + y ^ 2) ^ 2) *
          Real.sin T ^ 2 +
        4 * y ^ 2 * ((x + w) ^ 2 + (x - w) ^ 2) * Real.cos T ^ 2 := by
  let C (k : ℝ) : ℂ :=
    -((k ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.cos T : ℂ) -
      2 * Complex.I * (k : ℂ) * (y : ℂ) * (Real.sin T : ℂ)
  let S (k : ℝ) : ℂ :=
    -((k ^ 2 + y ^ 2 : ℝ) : ℂ) * (Real.sin T : ℂ) +
      2 * Complex.I * (k : ℂ) * (y : ℂ) * (Real.cos T : ℂ)
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  simp only [Fin.sum_univ_two]
  change
    (Complex.normSq (radianPhase (A + B) * C (x + z)) +
      Complex.normSq (radianPhase (A + G) * S (x + w))) +
    (Complex.normSq (-radianPhase (A - G) * S (x - w)) +
      Complex.normSq (radianPhase (A - B) * C (x - z))) = _
  simp only [Complex.normSq_mul, Complex.normSq_neg, radianPhase_normSq, one_mul]
  dsimp only [C, S]
  simp only [diagonal_acceleration_normSq, offdiagonal_acceleration_normSq]
  ring

end QuantumAlgorithm.OpenQuestions.MUB6
