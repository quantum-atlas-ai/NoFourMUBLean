import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellVelocityBounds
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCoordinateNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianDerivative
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianSecondDerivative
import QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.TaylorHelpers.UnitIntervalTaylor
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryVelocityNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryAccelerationNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryAccelerationContinuous
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open MeasureTheory Set

namespace QuantumAlgorithm.OpenQuestions.MUB6

private theorem unitaryCoordinates_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryCoordinates (M - N) = unitaryCoordinates M - unitaryCoordinates N := by
  rfl

/-- The actual radian matrix path satisfies the cell displacement and weighted
Taylor bounds in the precise entrywise Frobenius norm. -/
theorem unitary_radian_cell_taylor (A T B G x y z w h : ℝ)
    (hh : 0 ≤ h) (hx : |x| ≤ h) (hy : |y| ≤ h)
    (hz : |z| ≤ h) (hw : |w| ≤ h) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) -
        unitaryRadianMatrix A T B G) ≤ Real.sqrt 6 * h ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) -
        unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
      Real.sqrt 42 / 2 * h ^ 2 := by
  let f : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun s =>
    unitaryCoordinates
      (unitaryRadianMatrix (A + s * x) (T + s * y) (B + s * z) (G + s * w))
  let v : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun s =>
    unitaryCoordinates
      (unitaryRadianVelocity (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w)
  let a : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun s =>
    unitaryCoordinates
      (unitaryRadianAcceleration (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w)
  have hf (s : ℝ) : HasDerivAt f (v s) s :=
    unitary_radian_path_hasDerivAt A T B G x y z w s
  have hv (s : ℝ) : HasDerivAt v (a s) s :=
    unitary_radian_velocity_hasDerivAt A T B G x y z w s
  have hvBound (s : ℝ) : ‖v s‖ ≤ Real.sqrt 6 * h := by
    apply (sq_le_sq₀ (norm_nonneg (v s))
      (mul_nonneg (Real.sqrt_nonneg 6) hh)).mp
    dsimp only [v]
    rw [unitary_coordinates_norm, unitary_radian_velocity_frobenius_sq,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    exact unitary_first_velocity_square_bound x y z w (T + s * y) h hh hx hy hz hw
  have haBound (s : ℝ) : ‖a s‖ ≤ Real.sqrt 42 * h ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg (a s))
      (mul_nonneg (Real.sqrt_nonneg 42) (sq_nonneg h))).mp
    have hBudget : (Real.sqrt 42 * h ^ 2) ^ 2 = 42 * h ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 42)]
      ring
    dsimp only [a]
    rw [unitary_coordinates_norm, unitary_radian_acceleration_frobenius_sq, hBudget]
    exact unitary_second_velocity_square_bound x y z w (T + s * y) h hh hx hy hz hw
  have hvContinuous : Continuous v :=
    continuous_iff_continuousAt.mpr fun s => (hv s).continuousAt
  have hvIntegrable : IntervalIntegrable v volume (0 : ℝ) 1 :=
    hvContinuous.intervalIntegrable 0 1
  have hFTC : (∫ s in (0 : ℝ)..1, v s) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) hvIntegrable
  have hFirst : ‖f 1 - f 0‖ ≤ Real.sqrt 6 * h := by
    have hIntegralBound : ‖∫ s in (0 : ℝ)..1, v s‖ ≤
        (Real.sqrt 6 * h) * |1 - (0 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hvBound s)
    rw [hFTC] at hIntegralBound
    simpa only [sub_zero, abs_one, mul_one] using hIntegralBound
  have haContinuous : Continuous a :=
    unitary_radian_acceleration_continuous A T B G x y z w
  have hSecond : ‖f 1 - f 0 - v 0‖ ≤ (Real.sqrt 42 * h ^ 2) / 2 :=
    QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.Calculus.unit_interval_taylor_bound f v a (Real.sqrt 42 * h ^ 2)
      (fun s _ => hf s) (fun s _ => hv s) haContinuous.continuousOn
      (fun s _ => haBound s)
  constructor
  · rw [← unitary_coordinates_norm, unitaryCoordinates_sub]
    simpa only [f, one_mul, zero_mul, add_zero] using hFirst
  · rw [← unitary_coordinates_norm, unitaryCoordinates_sub, unitaryCoordinates_sub]
    have hBudget : (Real.sqrt 42 * h ^ 2) / 2 = Real.sqrt 42 / 2 * h ^ 2 := by ring
    rw [hBudget] at hSecond
    simpa only [f, v, one_mul, zero_mul, add_zero] using hSecond

end QuantumAlgorithm.OpenQuestions.MUB6
