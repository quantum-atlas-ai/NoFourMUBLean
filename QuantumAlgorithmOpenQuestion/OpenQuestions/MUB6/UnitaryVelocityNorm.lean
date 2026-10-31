import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianData
import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The exact entrywise Frobenius square of the angular velocity. Unit
phases disappear from each modulus square; the two opposite phase speeds
cancel their mixed terms. -/
theorem unitary_radian_velocity_frobenius_sq
    (A T B G x y z w : ℝ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (unitaryRadianVelocity A T B G x y z w) ^ 2 =
      2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 +
        w ^ 2 * Real.sin T ^ 2) := by
  have hPhase (r : ℝ) : Complex.normSq (radianPhase r) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [radianPhase, Complex.norm_exp_I_mul_ofReal]
  have hMinus (d e C S : ℝ) :
      Complex.normSq (Complex.I * (d : ℂ) * (C : ℂ) -
        (e : ℂ) * (S : ℂ)) = d ^ 2 * C ^ 2 + e ^ 2 * S ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hPlus (d e S C : ℝ) :
      Complex.normSq (Complex.I * (d : ℂ) * (S : ℂ) +
        (e : ℂ) * (C : ℂ)) = d ^ 2 * S ^ 2 + e ^ 2 * C ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  simp only [Fin.sum_univ_two]
  change
    (Complex.normSq (radianPhase (A + B) *
      (Complex.I * ((x + z : ℝ) : ℂ) * (Real.cos T : ℂ) -
        (y : ℂ) * (Real.sin T : ℂ))) +
      Complex.normSq (radianPhase (A + G) *
        (Complex.I * ((x + w : ℝ) : ℂ) * (Real.sin T : ℂ) +
          (y : ℂ) * (Real.cos T : ℂ)))) +
    (Complex.normSq (-radianPhase (A - G) *
      (Complex.I * ((x - w : ℝ) : ℂ) * (Real.sin T : ℂ) +
        (y : ℂ) * (Real.cos T : ℂ))) +
      Complex.normSq (radianPhase (A - B) *
        (Complex.I * ((x - z : ℝ) : ℂ) * (Real.cos T : ℂ) -
          (y : ℂ) * (Real.sin T : ℂ)))) =
      2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 +
        w ^ 2 * Real.sin T ^ 2)
  simp only [Complex.normSq_mul, Complex.normSq_neg, hPhase, one_mul,
    hMinus, hPlus]
  calc
    _ = 2 * (x ^ 2 + y ^ 2) * (Real.sin T ^ 2 + Real.cos T ^ 2) +
        2 * (z ^ 2 * Real.cos T ^ 2 + w ^ 2 * Real.sin T ^ 2) := by ring
    _ = _ := by
      rw [Real.sin_sq_add_cos_sq]
      ring

end QuantumAlgorithm.OpenQuestions.MUB6
