import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedFlatDirection
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.DirectionSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.PolarComparator
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.PhaseTaylor
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedPhaseEquation
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ClosedUniformBins
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryParameterization
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedSeedPhaseEquations
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FlatNormTest
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellVelocityBounds
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCoordinateNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCycleRadianBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianDerivative
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianSecondDerivative
import QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.TaylorHelpers.UnitIntervalTaylor
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryAccelerationContinuous
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryVelocityNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryAccelerationNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellTaylor
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellTaylorCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ComparisonProjectionPythagoras
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockData
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockData
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockDisplacement
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockGrams
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisModel
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionDeficit
import Mathlib.LinearAlgebra.Matrix.Notation
import QuantumAlgorithm.Concepts.NativeNumerics.PhaseSynthesis.FinitePhaseGrid.FinitePhaseGrid
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedRemainderSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedJacobianSupport
import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
open QuantumAlgorithm.Concepts.NativeNumerics.PhaseSynthesis
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix ComplexOrder
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6DirectionCertificateRegression

/-- Bind the expansion to its full frozen type. -/
example : ∀ (D J R : ℂ), Complex.normSq (D + J + R) = 1 →
    (Complex.normSq D - 1) / 2 + (star D * J).re +
      (star D * R).re + Complex.normSq (J + R) / 2 = 0 :=
  flatness_expansion

/-- Bind the finite weighted bound, including arbitrary complex displacements. -/
example : ∀ {ι : Type} [Fintype ι] (y : ι → ℝ) (Z : ι → ℂ) (m z2 : ℝ),
    0 ≤ m → (∀ i, -y i ≤ m) →
    (∑ i, Complex.normSq (Z i)) ≤ z2 →
    -(∑ i, y i * Complex.normSq (Z i)) / 2 ≤ m * z2 / 2 :=
  @negative_weight_quadratic_bound

/-- Bind the derived certificate inequality, with support hypotheses separate. -/
example : ∀ {ι : Type} [Fintype ι] (D J R : ι → ℂ) (y : ι → ℝ)
    (L E m z2 : ℝ),
    (∀ i, Complex.normSq (D i + J i + R i) = 1) →
    (∑ i, -(y i * (star (D i) * J i).re)) ≤ L →
    (∑ i, -(y i * (star (D i) * R i).re)) ≤ E →
    0 ≤ m → (∀ i, -y i ≤ m) →
    (∑ i, Complex.normSq (J i + R i)) ≤ z2 →
    (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) ≤ L + E + m * z2 / 2 :=
  @flat_direction_bound

/-- Bind the strict rejection consumer. -/
example : ∀ {ι : Type} [Fintype ι] (D J R : ι → ℂ) (y : ι → ℝ)
    (L E m z2 : ℝ),
    (∑ i, -(y i * (star (D i) * J i).re)) ≤ L →
    (∑ i, -(y i * (star (D i) * R i).re)) ≤ E →
    0 ≤ m → (∀ i, -y i ≤ m) →
    (∑ i, Complex.normSq (J i + R i)) ≤ z2 →
    L + E + m * z2 / 2 < (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) →
    ¬ (∀ i, Complex.normSq (D i + J i + R i) = 1) :=
  @not_flat_of_direction_violation

/-- Negative weight with a genuinely imaginary increment reaches the bound. -/
example : -(∑ _i : Fin 1, (-2 : ℝ) * Complex.normSq Complex.I) / 2 ≤ 2 * 1 / 2 := by
  exact negative_weight_quadratic_bound (fun _ : Fin 1 => (-2 : ℝ))
    (fun _ => Complex.I) 2 1 (by norm_num) (by intro i; norm_num) (by simp)

/-- Replacing the negative part by zero would be unsound. -/
example : ¬ (-(∑ _i : Fin 1, (-2 : ℝ) * Complex.normSq Complex.I) / 2 ≤ 0) := by
  norm_num

/-- The sharp boundary is feasible, and must be retained rather than rejected. -/
example : (∀ _i : Fin 1, Complex.normSq ((0 : ℂ) + Complex.I + 0) = 1) ∧
    (∑ _i : Fin 1, (-2 : ℝ) * ((Complex.normSq (0 : ℂ) - 1) / 2)) =
      0 + 0 + 2 * 1 / 2 := by
  constructor
  · intro i
    simp
  · norm_num

/-- A concrete strict separator excludes the proposed flat completion. -/
example : ¬ (∀ _i : Fin 1, Complex.normSq ((2 : ℂ) + 0 + 0) = 1) := by
  apply not_flat_of_direction_violation (fun _ : Fin 1 => (2 : ℂ))
    (fun _ => 0) (fun _ => 0) (fun _ => (1 : ℝ)) 0 0 0 0
  all_goals norm_num

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.flatness_expansion
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.negative_weight_quadratic_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.flat_direction_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.not_flat_of_direction_violation

/-- The reusable Frobenius interface is exactly the entrywise squared energy. -/
example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A ^ 2 =
      ∑ i, ∑ j, Complex.normSq (A i j) :=
  QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq A

/-- Actual left and right Gram identities suffice; no default matrix norm is used. -/
example (U A V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U * A * V) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _ hV,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ hU]

#print axioms QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq_trace
#print axioms QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left
#print axioms QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right

/-- Full frozen type of G5. -/
example : ∀ {σ ι : Type} [Fintype σ] [Fintype ι]
  (c j r x : σ → ℝ) (D J R : ι → ℂ) (y : ι → ℝ) (L E m z2 : ℝ),
  (∀ s, c s + j s + r s = 0) →
  (∀ i, Complex.normSq (D i + J i + R i) = 1) →
  (∑ s, -(x s * j s)) + (∑ i, -(y i * (star (D i) * J i).re)) ≤ L →
  (∑ s, -(x s * r s)) + (∑ i, -(y i * (star (D i) * R i).re)) ≤ E →
  0 ≤ m → (∀ i, -y i ≤ m) →
  (∑ i, Complex.normSq (J i + R i)) ≤ z2 →
  (∑ s, x s * c s) + (∑ i, y i * ((Complex.normSq (D i) - 1) / 2)) ≤
    L + E + m * z2 / 2 :=
  @seed_flat_direction_bound

/-- Full frozen type of G6. -/
example : ∀ (gs s : Fin 9 → ℝ) (gtheta theta : Fin 4 → ℝ) (Rs h : ℝ),
  0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 → (∀ k, |theta k| ≤ h) →
  -((∑ k, gs k * s k) + (∑ k, gtheta k * theta k)) ≤
    Rs * Real.sqrt (∑ k, gs k ^ 2) + h * (∑ k, |gtheta k|) :=
  @shared_linear_support_bound

/-- Full frozen type of G7. -/
example : ∀ {ι : Type} [Fintype ι] (D R : ι → ℂ) (y : ι → ℝ) (Er : ℝ),
  0 ≤ Er → (∑ i, Complex.normSq (R i)) ≤ Er ^ 2 →
  -(∑ i, y i * (star (D i) * R i).re) ≤
    Er * Real.sqrt (∑ i, Complex.normSq (D i) * (y i ^ 2)) :=
  @flat_remainder_support_bound

/-- Full frozen type of G8. -/
example : ∀ {a ell q : ℝ}, 0 < a → 0 ≤ ell → ell ≤ q → q < a →
  0 < Real.sqrt a + Real.sqrt (a - ell) ∧
  0 < Real.sqrt a + Real.sqrt (a - q) ∧
  Real.sqrt a - Real.sqrt (a - ell) =
    ell / (Real.sqrt a + Real.sqrt (a - ell)) ∧
  0 ≤ Real.sqrt a - Real.sqrt (a - ell) ∧
  Real.sqrt a - Real.sqrt (a - ell) ≤
    ell / (Real.sqrt a + Real.sqrt (a - q)) :=
  @polar_sqrt_gap

/-- Full frozen type of G9. -/
example : ∀ {a ell0 ell1 q : ℝ}, 0 < a → 0 ≤ ell0 → 0 ≤ ell1 →
  ell0 + ell1 ≤ q → q < a →
  0 < Real.sqrt a + Real.sqrt (a - q) ∧
  (Real.sqrt a - Real.sqrt (a - ell0)) ^ 2 +
    (Real.sqrt a - Real.sqrt (a - ell1)) ^ 2 ≤
    (q / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 :=
  @polar_two_deficit_square_bound

/-- Seed and flat linear terms cancel; bounding them separately loses sharpness. -/
example : (∑ _s : Fin 1, (1 : ℝ) * 2) +
    (∑ _i : Fin 1, (-1 : ℝ) * ((Complex.normSq (1 : ℂ) - 1) / 2)) ≤
      0 + 0 + 1 * 4 / 2 := by
  apply seed_flat_direction_bound (fun _ : Fin 1 => (2 : ℝ))
    (fun _ => -2) (fun _ => 0) (fun _ => 1)
    (fun _ : Fin 1 => (1 : ℂ)) (fun _ => -2) (fun _ => 0)
    (fun _ => (-1 : ℝ)) 0 0 1 4
  all_goals norm_num [Complex.normSq_apply]

/-- The support bound includes the zero-radius boundary. -/
example (gs : Fin 9 → ℝ) (gt : Fin 4 → ℝ) :
    -((∑ k, gs k * 0) + (∑ k, gt k * 0)) ≤
      0 * Real.sqrt (∑ k, gs k ^ 2) + 0 * (∑ k, |gt k|) := by
  apply shared_linear_support_bound gs (fun _ => 0) gt (fun _ => 0) 0 0
  all_goals simp

/-- A nonzero seed ball and angular box simultaneously attain the support. -/
example : -((∑ _k : Fin 9, (1 : ℝ) * (-1)) +
    (∑ _k : Fin 4, (1 : ℝ) * (-1))) ≤
      3 * Real.sqrt (∑ _k : Fin 9, (1 : ℝ) ^ 2) +
        1 * (∑ _k : Fin 4, |(1 : ℝ)|) := by
  apply shared_linear_support_bound (fun _ => 1) (fun _ => -1)
    (fun _ => 1) (fun _ => -1) 3 1
  all_goals norm_num

/-- A genuinely imaginary remainder reaches its real Euclidean support. -/
example : -(∑ _i : Fin 1, (-2 : ℝ) * (star Complex.I * Complex.I).re) ≤
    1 * Real.sqrt (∑ _i : Fin 1, Complex.normSq Complex.I * ((-2 : ℝ) ^ 2)) := by
  exact flat_remainder_support_bound (fun _ : Fin 1 => Complex.I)
    (fun _ => Complex.I) (fun _ => (-2 : ℝ)) 1 (by norm_num) (by simp)

/-- The zero-deficit polar comparison at the actual scale a = 6. -/
example : 0 < Real.sqrt 6 + Real.sqrt (6 - (0 : ℝ)) ∧
    (Real.sqrt 6 - Real.sqrt (6 - (0 : ℝ))) ^ 2 +
      (Real.sqrt 6 - Real.sqrt (6 - (0 : ℝ))) ^ 2 ≤
        (0 / (Real.sqrt 6 + Real.sqrt (6 - (0 : ℝ)))) ^ 2 := by
  exact polar_two_deficit_square_bound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Nonzero deficits are bounded at scale a = 6 without assuming a polar factor. -/
example : 0 < Real.sqrt 6 + Real.sqrt (6 - (3 : ℝ)) ∧
    (Real.sqrt 6 - Real.sqrt (6 - (1 : ℝ))) ^ 2 +
      (Real.sqrt 6 - Real.sqrt (6 - (2 : ℝ))) ^ 2 ≤
        (3 / (Real.sqrt 6 + Real.sqrt (6 - (3 : ℝ)))) ^ 2 := by
  exact polar_two_deficit_square_bound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_flat_direction_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.shared_linear_support_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.flat_remainder_support_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.polar_sqrt_gap
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.polar_two_deficit_square_bound

/-- Full frozen type of G11. -/
example : ∀ (u v rho tau : ℂ) (Rs : ℝ),
  Complex.normSq rho ≤ (Rs ^ 2 / 2) ^ 2 →
  Complex.normSq tau ≤ (Rs ^ 2 / 2) ^ 2 →
  -(star u * rho).re - (star v * tau).re ≤
    (Rs ^ 2 / 2) *
      (Real.sqrt (Complex.normSq u) + Real.sqrt (Complex.normSq v)) :=
  @seed_pair_remainder_support

/-- Full frozen type of G12. -/
example : ∀ (A : Matrix (Fin 20) (Fin 13) ℝ) (y : Fin 20 → ℝ)
  (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h : ℝ),
  0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 → (∀ k, |theta k| ≤ h) →
  -(y ⬝ᵥ (A *ᵥ Fin.append s theta)) ≤
    Rs * Real.sqrt (∑ k : Fin 9, (y ᵥ* A) (Fin.castAdd 4 k) ^ 2) +
      h * (∑ k : Fin 4, |(y ᵥ* A) (Fin.natAdd 9 k)|) :=
  @shared_jacobian_support_bound

/-- Both seed complex remainders can be imaginary and nonzero. -/
example : -(star (-Complex.I) * (2 * Complex.I)).re -
    (star (-Complex.I) * (2 * Complex.I)).re ≤
      ((2 : ℝ) ^ 2 / 2) *
        (Real.sqrt (Complex.normSq (-Complex.I)) +
          Real.sqrt (Complex.normSq (-Complex.I))) := by
  exact seed_pair_remainder_support (-Complex.I) (-Complex.I)
    (2 * Complex.I) (2 * Complex.I) 2 (by norm_num) (by norm_num)

/-- The seed support includes the zero-radius boundary. -/
example (u v : ℂ) : -(star u * 0).re - (star v * 0).re ≤
    ((0 : ℝ) ^ 2 / 2) *
      (Real.sqrt (Complex.normSq u) + Real.sqrt (Complex.normSq v)) := by
  exact seed_pair_remainder_support u v 0 0 0 (by simp) (by simp)

/-- A nonzero full Jacobian direction is supported by the same ball and box. -/
example : -((fun _ : Fin 20 => (1 : ℝ)) ⬝ᵥ
    ((fun (_ : Fin 20) (_ : Fin 13) => (1 : ℝ)) *ᵥ
      Fin.append (fun _ : Fin 9 => (-1 : ℝ)) (fun _ : Fin 4 => (-1 : ℝ)))) ≤
    3 * Real.sqrt (∑ k : Fin 9,
      ((fun _ : Fin 20 => (1 : ℝ)) ᵥ*
        (fun (_ : Fin 20) (_ : Fin 13) => (1 : ℝ))) (Fin.castAdd 4 k) ^ 2) +
    1 * (∑ k : Fin 4, |((fun _ : Fin 20 => (1 : ℝ)) ᵥ*
      (fun (_ : Fin 20) (_ : Fin 13) => (1 : ℝ))) (Fin.natAdd 9 k)|) := by
  apply shared_jacobian_support_bound
  all_goals norm_num

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_pair_remainder_support
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.shared_jacobian_support_bound

/-- Full frozen type of G10. -/
example : ∀ (Y : Matrix (Fin 2) (Fin 2) ℂ) {a q : ℝ},
  0 < a →
  (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef →
  (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re ≤ q → q < a →
  ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt a • V) ≤
      q / (Real.sqrt a + Real.sqrt (a - q)) :=
  @polar_deficit_comparator

/-- Full frozen type of G13. -/
example : ∀ (t : ℝ),
  ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 :=
  @phase_taylor_remainder

/-- An actual zero-deficit matrix at a = 6 receives an exact unitary comparator. -/
example : ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (Real.sqrt 6 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Real.sqrt 6 • V) ≤
      0 / (Real.sqrt 6 + Real.sqrt (6 - (0 : ℝ))) := by
  have hDef : (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Real.sqrt 6 • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (Real.sqrt 6 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    simp [Matrix.conjTranspose_smul, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  apply polar_deficit_comparator _ (a := 6) (q := 0) (by norm_num)
  · rw [hDef]
    exact Matrix.PosSemidef.zero
  · rw [hDef]
    simp
  · norm_num

/-- A genuinely positive deficit at a = 6 also yields a unitary comparator. -/
example : ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Real.sqrt 6 • V) ≤
      4 / (Real.sqrt 6 + Real.sqrt (6 - (4 : ℝ))) := by
  have hDef : (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← sub_smul]
    norm_num
  apply polar_deficit_comparator _ (a := 6) (q := 4) (by norm_num)
  · rw [hDef]
    exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  · rw [hDef]
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply]
  · norm_num

/-- The sharp phase bound is global, including a negative unit phase. -/
example : ‖Complex.exp (-Complex.I) - 1 + Complex.I‖ ≤ (1 : ℝ) / 2 := by
  simpa using phase_taylor_remainder (-1)

/-- At zero phase the same theorem produces zero error. -/
example : ‖Complex.exp (Complex.I * (0 : ℂ)) - 1 - Complex.I * (0 : ℂ)‖ ≤
    (0 : ℝ) ^ 2 / 2 := phase_taylor_remainder 0

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.polar_deficit_comparator
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.phase_taylor_remainder

/-- Full frozen type of G15. -/
example : ∀ (B : Matrix (Fin 2) (Fin 4) ℂ) (D : Matrix (Fin 4) (Fin 4) ℂ)
  (KB KC : Matrix (Fin 4) (Fin 2) ℂ),
  KBᴴ * KB = 1 → KCᴴ * KC = 1 →
  Bᴴ * B + Dᴴ * D = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) →
  let Y := KCᴴ * D * KB
  let P := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
  (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y =
      (B * KB)ᴴ * (B * KB) + (P * D * KB)ᴴ * (P * D * KB) ∧
  ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
  ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re =
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2 :=
  @completion_deficit_gram

/-- Arbitrarily large nonzero negative phases remain in the sharp family. -/
example (r : ℝ) (_hr : 0 < r) :
    ‖Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) - 1 -
      Complex.I * ((-r : ℝ) : ℂ)‖ ≤ r ^ 2 / 2 := by
  simpa only [neg_sq] using phase_taylor_remainder (-r)

/-- A concrete nonzero completion block supplies PSD and trace to the polar theorem. -/
example : let K : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0; 0, 0]
    let D := Real.sqrt 6 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Kᴴ * D * K - Real.sqrt 6 • V) ≤ 0 := by
  let K : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0; 0, 0]
  let D := Real.sqrt 6 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  change ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Kᴴ * D * K - Real.sqrt 6 • V) ≤ 0
  have hK : Kᴴ * K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, Matrix.mul_apply, Fin.sum_univ_succ]
  have hBlocks : (0 : Matrix (Fin 2) (Fin 4) ℂ)ᴴ *
      (0 : Matrix (Fin 2) (Fin 4) ℂ) + Dᴴ * D =
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp [D, Matrix.conjTranspose_smul, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  obtain ⟨_, hPSD, hTrace⟩ := completion_deficit_gram 0 D K K hK hK hBlocks
  have hPK : ((1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ) * K = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hK,
      Matrix.mul_one, sub_self]
  have hPDK : ((1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ) * D * K = 0 := by
    dsimp only [D]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPK, smul_zero]
  have hTraceZero : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Kᴴ * D * K)ᴴ * (Kᴴ * D * K)).trace.re ≤ 0 := by
    rw [hTrace, hPDK]
    simp [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius]
  simpa only [zero_div] using polar_deficit_comparator (Kᴴ * D * K)
    (a := 6) (q := 0) (by norm_num) hPSD hTraceZero (by norm_num)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_deficit_gram

/-- Reuse the actual full-circle representative, including the positive real endpoint. -/
example (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 2 * Real.pi ∧ Complex.exp ((t : ℂ) * Complex.I) = v :=
  QuantumAlgorithm.Concepts.NativeNumerics.PhaseSynthesis.phase_angle_representative v hv

#print axioms QuantumAlgorithm.Concepts.NativeNumerics.PhaseSynthesis.phase_angle_representative

/-- Full frozen type of the actual seed phase equation. -/
example : ∀ (p : Fin 5 → ℂ) (t : Fin 5 → ℝ) (Rs : ℝ),
  (∀ k, Complex.normSq (p k) = 1) → (∑ k, t k ^ 2) ≤ Rs ^ 2 →
  1 + (∑ k, p k * Complex.exp (Complex.I * (t k : ℂ))) = 0 →
  ∃ rho : ℂ,
    (1 + (∑ k, p k)) / Complex.I + (∑ k, p k * (t k : ℂ)) + rho = 0 ∧
    Complex.normSq rho ≤ (Rs ^ 2 / 2) ^ 2 :=
  @seed_phase_sum_equation

/-- A full-turn displacement is feasible and forces a genuinely nonzero seed remainder. -/
example : ∃ rho : ℂ, rho ≠ 0 ∧
    Complex.normSq rho ≤ ((10 * Real.pi) ^ 2 / 2) ^ 2 := by
  let p : Fin 5 → ℂ := ![1, 1, -1, -1, -1]
  have hUnit (k : Fin 5) : Complex.normSq (p k) = 1 := by
    fin_cases k <;> norm_num [p]
  have hPhase : (∑ _k : Fin 5, (2 * Real.pi) ^ 2) ≤ (10 * Real.pi) ^ 2 := by
    norm_num
    nlinarith [sq_nonneg Real.pi]
  have hTurn : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hExact : 1 + (∑ k, p k *
      Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ))) = 0 := by
    simp_rw [hTurn]
    norm_num [p, Fin.sum_univ_succ]
  obtain ⟨rho, hEq, hBound⟩ :=
    seed_phase_sum_equation p (fun _ => 2 * Real.pi) (10 * Real.pi)
      hUnit hPhase hExact
  refine ⟨rho, ?_, hBound⟩
  intro hZero
  rw [hZero] at hEq
  have hReal := congrArg Complex.re hEq
  norm_num [p, Fin.sum_univ_succ] at hReal

/-- Zero displacement returns the same exact seed equation with zero error radius. -/
example : ∃ rho : ℂ,
    (1 + (∑ k : Fin 5, (![1, 1, -1, -1, -1] : Fin 5 → ℂ) k)) / Complex.I +
      (∑ k : Fin 5, (![1, 1, -1, -1, -1] : Fin 5 → ℂ) k * (0 : ℂ)) + rho = 0 ∧
    Complex.normSq rho ≤ ((0 : ℝ) ^ 2 / 2) ^ 2 := by
  apply seed_phase_sum_equation (![1, 1, -1, -1, -1] : Fin 5 → ℂ)
    (fun _ => 0) 0
  · intro k
    fin_cases k <;> norm_num
  · simp
  · norm_num [Fin.sum_univ_succ]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_phase_sum_equation

/-- Full frozen closed-bin type includes the genuine finite index. -/
example : ∀ (N k : ℕ) (x : ℝ), 0 < N → 0 < k → 0 ≤ x → x ≤ (k : ℝ) / (N : ℝ) →
  ∃ j : Fin k,
    (j.val : ℝ) / (N : ℝ) ≤ x ∧ x ≤ ((j.val : ℝ) + 1) / (N : ℝ) ∧
    |2 * Real.pi * (x - ((j.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
      Real.pi / (N : ℝ) :=
  @closed_uniform_bin_cover

/-- At the right endpoint the only legal index is zero, not the floor index one. -/
example : ∃ j : Fin 1, j = 0 ∧
    (j.val : ℝ) / 4 ≤ (1 : ℝ) / 4 ∧
    (1 : ℝ) / 4 ≤ ((j.val : ℝ) + 1) / 4 ∧
    |2 * Real.pi * ((1 : ℝ) / 4 - ((j.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 := by
  obtain ⟨j, hLo, hHi, hErr⟩ :=
    closed_uniform_bin_cover 4 1 (1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨j, Subsingleton.elim _ _, hLo, hHi, hErr⟩

/-- The same closed bin includes its left endpoint. -/
example : ∃ j : Fin 1,
    (j.val : ℝ) / 4 ≤ 0 ∧ 0 ≤ ((j.val : ℝ) + 1) / 4 ∧
    |2 * Real.pi * (0 - ((j.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 := by
  exact closed_uniform_bin_cover 4 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- A genuine interior point is also assigned a legal finite bin. -/
example : ∃ j : Fin 1,
    (j.val : ℝ) / 4 ≤ (1 : ℝ) / 8 ∧
    (1 : ℝ) / 8 ≤ ((j.val : ℝ) + 1) / 4 ∧
    |2 * Real.pi * ((1 : ℝ) / 8 - ((j.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 := by
  exact closed_uniform_bin_cover 4 1 (1 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.closed_uniform_bin_cover

/-- Full frozen parameterization retains every unitary, including zero entries. -/
example : ∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
    ∃ alpha t beta gamma : ℝ,
      0 ≤ alpha ∧ alpha ≤ 1 / 2 ∧ 0 ≤ t ∧ t ≤ 1 / 4 ∧
      0 ≤ beta ∧ beta ≤ 1 ∧ 0 ≤ gamma ∧ gamma ≤ 1 ∧
      V = unitaryCycles alpha t beta gamma :=
  @unitary_closed_parameterization

/-- The actual identity obtains bounded parameters without a nonzero-entry premise. -/
example : ∃ alpha t beta gamma : ℝ,
    0 ≤ alpha ∧ alpha ≤ 1 / 2 ∧ 0 ≤ t ∧ t ≤ 1 / 4 ∧
    0 ≤ beta ∧ beta ≤ 1 ∧ 0 ≤ gamma ∧ gamma ≤ 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = unitaryCycles alpha t beta gamma := by
  exact unitary_closed_parameterization 1 (one_mem _)

/-- A zero-diagonal unitary exercises the other degenerate trigonometric endpoint. -/
example : ∃ alpha t beta gamma : ℝ,
    0 ≤ alpha ∧ alpha ≤ 1 / 2 ∧ 0 ≤ t ∧ t ≤ 1 / 4 ∧
    0 ≤ beta ∧ beta ≤ 1 ∧ 0 ≤ gamma ∧ gamma ≤ 1 ∧
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      unitaryCycles alpha t beta gamma := by
  apply unitary_closed_parameterization
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_closed_parameterization

/-- Full frozen type of G18. -/
example : ∀ (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ),
  0 < N → 4 ∣ N → V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
  ∃ alpha t beta gamma : ℝ,
  ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
    V = unitaryCycles alpha t beta gamma ∧
    (ja.val : ℝ) / (N : ℝ) ≤ alpha ∧
    alpha ≤ ((ja.val : ℝ) + 1) / (N : ℝ) ∧
    (jt.val : ℝ) / (N : ℝ) ≤ t ∧
    t ≤ ((jt.val : ℝ) + 1) / (N : ℝ) ∧
    (jb.val : ℝ) / (N : ℝ) ≤ beta ∧
    beta ≤ ((jb.val : ℝ) + 1) / (N : ℝ) ∧
    (jc.val : ℝ) / (N : ℝ) ≤ gamma ∧
    gamma ≤ ((jc.val : ℝ) + 1) / (N : ℝ) ∧
    |2 * Real.pi * (alpha - ((ja.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
      Real.pi / (N : ℝ) ∧
    |2 * Real.pi * (t - ((jt.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
      Real.pi / (N : ℝ) ∧
    |2 * Real.pi * (beta - ((jb.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
      Real.pi / (N : ℝ) ∧
    |2 * Real.pi * (gamma - ((jc.val : ℝ) + 1 / 2) / (N : ℝ))| ≤
      Real.pi / (N : ℝ) :=
  @unitary_uniform_cell_cover

/-- Full frozen type of G19. -/
example : ∀ (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ),
  Complex.normSq a = 1 →
  (∀ j, Complex.normSq (b j) = 1) →
  (∀ j, Complex.normSq (c j) = 1) →
  (∑ k, s k ^ 2) ≤ Rs ^ 2 →
  1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
    (∑ j, b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0 →
  1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
    (∑ j, c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0 →
  ∃ rhoX rhoY : ℂ,
    (1 + a + (∑ j, b j)) / Complex.I +
      a * (s 0 : ℂ) +
      (∑ j, b j * (s (Fin.castAdd 4 j).succ : ℂ)) + rhoX = 0 ∧
    (1 + a + (∑ j, c j)) / Complex.I +
      a * (s 0 : ℂ) +
      (∑ j, c j * (s (Fin.natAdd 4 j).succ : ℂ)) + rhoY = 0 ∧
    Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2 ∧
    Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2 :=
  @seed_shared_phase_equations

/-- Full frozen type of G20. -/
example : ∀ {ι : Type} [Fintype ι] (D Z : ι → ℂ) (z2 : ℝ),
  (∀ i, Complex.normSq (D i + Z i) = 1) →
  (∑ i, Complex.normSq (Z i)) ≤ z2 →
  (∑ i, (‖D i‖ - 1) ^ 2) ≤ z2 :=
  @flat_norm_test

/-- At the smallest allowed grid, identity has four genuine finite cell indices. -/
example : ∃ alpha t beta gamma : ℝ,
    ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = unitaryCycles alpha t beta gamma ∧
      |2 * Real.pi * (alpha - ((ja.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (t - ((jt.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (beta - ((jb.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (gamma - ((jc.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 := by
  obtain ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hV,
    _, _, _, _, _, _, _, _, ha, ht, hb, hc⟩ :=
    unitary_uniform_cell_cover 4 1 (by norm_num) (by norm_num) (one_mem _)
  exact ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hV, ha, ht, hb, hc⟩

/-- Zero diagonal entries also receive a finite cell at N=4, with no missing endpoint. -/
example : ∃ alpha t beta gamma : ℝ,
    ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        unitaryCycles alpha t beta gamma ∧
      |2 * Real.pi * (alpha - ((ja.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (t - ((jt.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (beta - ((jb.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 ∧
      |2 * Real.pi * (gamma - ((jc.val : ℝ) + 1 / 2) / 4)| ≤ Real.pi / 4 := by
  have hUnit : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hV,
    _, _, _, _, _, _, _, _, ha, ht, hb, hc⟩ :=
    unitary_uniform_cell_cover 4 _ (by norm_num) (by norm_num) hUnit
  exact ⟨alpha, t, beta, gamma, ja, jt, jb, jc, hV, ha, ht, hb, hc⟩

/-- Two feasible full-turn seed equations share a single nine-dimensional ball. -/
example : ∃ rhoX rhoY : ℂ, rhoX ≠ 0 ∧ rhoY ≠ 0 ∧
    Complex.normSq rhoX ≤ ((10 * Real.pi) ^ 2 / 2) ^ 2 ∧
    Complex.normSq rhoY ≤ ((10 * Real.pi) ^ 2 / 2) ^ 2 := by
  let b : Fin 4 → ℂ := ![1, -1, -1, -1]
  have hUnit (k : Fin 4) : Complex.normSq (b k) = 1 := by
    fin_cases k <;> norm_num [b]
  have hEnergy : (∑ _k : Fin 9, (2 * Real.pi) ^ 2) ≤ (10 * Real.pi) ^ 2 := by
    norm_num
    nlinarith [sq_nonneg Real.pi]
  have hTurn : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hExact : 1 + (1 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) +
      (∑ k, b k * Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ))) = 0 := by
    simp_rw [hTurn]
    norm_num [b, Fin.sum_univ_succ]
  obtain ⟨rhoX, rhoY, hEqX, hEqY, hBoundX, hBoundY⟩ :=
    seed_shared_phase_equations 1 b b (fun _ => 2 * Real.pi) (10 * Real.pi)
      (by norm_num) hUnit hUnit hEnergy hExact hExact
  refine ⟨rhoX, rhoY, ?_, ?_, hBoundX, hBoundY⟩
  · intro hZero
    rw [hZero] at hEqX
    have hReal := congrArg Complex.re hEqX
    norm_num [b, Fin.sum_univ_succ] at hReal
  · intro hZero
    rw [hZero] at hEqY
    have hReal := congrArg Complex.re hEqY
    norm_num [b, Fin.sum_univ_succ] at hReal

/-- Both actual seed equations at zero displacement return zero remainders. -/
example : ∃ rhoX rhoY : ℂ, rhoX = 0 ∧ rhoY = 0 := by
  let b : Fin 4 → ℂ := ![1, -1, -1, -1]
  have hUnit (k : Fin 4) : Complex.normSq (b k) = 1 := by
    fin_cases k <;> norm_num [b]
  have hExact : 1 + (1 : ℂ) * Complex.exp (Complex.I * (0 : ℂ)) +
      (∑ k, b k * Complex.exp (Complex.I * (0 : ℂ))) = 0 := by
    norm_num [b, Fin.sum_univ_succ]
  obtain ⟨rhoX, rhoY, hEqX, hEqY, _, _⟩ :=
    seed_shared_phase_equations 1 b b (fun _ => 0) 0
      (by norm_num) hUnit hUnit (by simp) hExact hExact
  refine ⟨rhoX, rhoY, ?_, ?_⟩
  · simpa [b, Fin.sum_univ_succ] using hEqX
  · simpa [b, Fin.sum_univ_succ] using hEqY

/-- A nonzero displacement attains equality in the norm test. -/
example : (∑ _i : Fin 1, (‖(2 : ℂ)‖ - 1) ^ 2) ≤ 1 := by
  exact flat_norm_test (fun _ : Fin 1 => (2 : ℂ)) (fun _ => (-1 : ℂ)) 1
    (by intro i; norm_num) (by norm_num [Fin.sum_univ_one])

/-- With a smaller displacement budget, this actual center cannot be flat. -/
example (Z : Fin 1 → ℂ) (hZ : (∑ i, Complex.normSq (Z i)) ≤ (1 : ℝ) / 2) :
    ¬ ∀ i, Complex.normSq ((2 : ℂ) + Z i) = 1 := by
  intro hFlat
  have hBound := flat_norm_test (fun _ : Fin 1 => (2 : ℂ)) Z (1 / 2) hFlat hZ
  norm_num [Fin.sum_univ_one] at hBound

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_uniform_cell_cover
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_shared_phase_equations
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.flat_norm_test

/-- Full frozen type of G21. -/
example : ∀ (x y z w T h : ℝ), 0 ≤ h →
  |x| ≤ h → |y| ≤ h → |z| ≤ h → |w| ≤ h →
  2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 +
    w ^ 2 * Real.sin T ^ 2) ≤ 6 * h ^ 2 :=
  @unitary_first_velocity_square_bound

/-- Full frozen type of G22. -/
example : ∀ (x y z w T h : ℝ), 0 ≤ h →
  |x| ≤ h → |y| ≤ h → |z| ≤ h → |w| ≤ h →
  (((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2) *
      Real.cos T ^ 2 +
    4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) * Real.sin T ^ 2 +
    (((x + w) ^ 2 + y ^ 2) ^ 2 + ((x - w) ^ 2 + y ^ 2) ^ 2) *
      Real.sin T ^ 2 +
    4 * y ^ 2 * ((x + w) ^ 2 + (x - w) ^ 2) * Real.cos T ^ 2 ≤
      42 * h ^ 4 :=
  @unitary_second_velocity_square_bound

/-- Full frozen Euclidean/Frobenius bridge. -/
example : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
    ‖unitaryCoordinates A‖ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A :=
  @unitary_coordinates_norm

/-- Nonzero velocities realize the sharp first-derivative squared constant. -/
example : 2 * ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 * Real.cos 0 ^ 2 +
    1 ^ 2 * Real.sin 0 ^ 2) ≤ 6 * 1 ^ 2 := by
  exact unitary_first_velocity_square_bound 1 1 1 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The same genuine nonzero velocities realize the sharp second constant 42. -/
example : (((1 + 1 : ℝ) ^ 2 + 1 ^ 2) ^ 2 + ((1 - 1 : ℝ) ^ 2 + 1 ^ 2) ^ 2) *
    Real.cos 0 ^ 2 +
  4 * 1 ^ 2 * ((1 + 1 : ℝ) ^ 2 + (1 - 1 : ℝ) ^ 2) * Real.sin 0 ^ 2 +
  (((1 + 1 : ℝ) ^ 2 + 1 ^ 2) ^ 2 + ((1 - 1 : ℝ) ^ 2 + 1 ^ 2) ^ 2) *
    Real.sin 0 ^ 2 +
  4 * 1 ^ 2 * ((1 + 1 : ℝ) ^ 2 + (1 - 1 : ℝ) ^ 2) * Real.cos 0 ^ 2 ≤
    42 * 1 ^ 4 := by
  exact unitary_second_velocity_square_bound 1 1 1 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Zero velocities at any angle have a zero squared budget. -/
example (T : ℝ) :
    (((0 + 0 : ℝ) ^ 2 + 0 ^ 2) ^ 2 + ((0 - 0 : ℝ) ^ 2 + 0 ^ 2) ^ 2) *
        Real.cos T ^ 2 +
      4 * 0 ^ 2 * ((0 + 0 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) * Real.sin T ^ 2 +
      (((0 + 0 : ℝ) ^ 2 + 0 ^ 2) ^ 2 + ((0 - 0 : ℝ) ^ 2 + 0 ^ 2) ^ 2) *
        Real.sin T ^ 2 +
      4 * 0 ^ 2 * ((0 + 0 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) * Real.cos T ^ 2 ≤ 0 := by
  simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero] using
    unitary_second_velocity_square_bound 0 0 0 0 T 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- This nonzero complex matrix distinguishes Frobenius from the default sup norm. -/
example : ‖unitaryCoordinates (!![1, Complex.I; 2 * Complex.I, -1] :
    Matrix (Fin 2) (Fin 2) ℂ)‖ = Real.sqrt 7 := by
  rw [unitary_coordinates_norm]
  norm_num [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius, Fin.sum_univ_two, Complex.normSq_apply]

/-- Real scaling of that same nonzero matrix uses the actual Euclidean target. -/
example : ‖unitaryCoordinates ((2 : ℝ) •
    (!![1, Complex.I; 2 * Complex.I, -1] : Matrix (Fin 2) (Fin 2) ℂ))‖ =
      Real.sqrt 28 := by
  rw [unitary_coordinates_norm]
  norm_num [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius, Fin.sum_univ_two,
    Matrix.smul_apply, Complex.normSq_apply]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_first_velocity_square_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_second_velocity_square_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_coordinates_norm

/-- Zero first velocity has zero budget at every angle. -/
example (T : ℝ) : 2 * ((0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 * Real.cos T ^ 2 +
    0 ^ 2 * Real.sin T ^ 2) ≤ 0 := by
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    unitary_first_velocity_square_bound 0 0 0 0 T 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The entire cycle/radian representation bridge has no angle restrictions. -/
example : ∀ (alpha t beta gamma : ℝ),
    unitaryCycles alpha t beta gamma =
      unitaryRadianMatrix (2 * Real.pi * alpha) (2 * Real.pi * t)
        (2 * Real.pi * beta) (2 * Real.pi * gamma) :=
  @unitary_cycles_radian

/-- Nonzero cycle parameters transfer with an explicit factor 2π in every angle. -/
example : unitaryCycles (1 / 4) (1 / 8) (1 / 2) (3 / 4) =
    unitaryRadianMatrix (Real.pi / 2) (Real.pi / 4) Real.pi (3 * Real.pi / 2) := by
  have ha : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have ht : 2 * Real.pi * (1 / 8) = Real.pi / 4 := by ring
  have hb : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have hg : 2 * Real.pi * (3 / 4) = 3 * Real.pi / 2 := by ring
  simpa only [ha, ht, hb, hg] using unitary_cycles_radian (1 / 4) (1 / 8) (1 / 2) (3 / 4)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_cycles_radian

/-- Full frozen actual derivative type of G24. -/
example : ∀ (A T B G x y z w tau : ℝ),
  HasDerivAt
    (fun s : ℝ => unitaryCoordinates
      (unitaryRadianMatrix (A + s * x) (T + s * y) (B + s * z) (G + s * w)))
    (unitaryCoordinates
      (unitaryRadianVelocity (A + tau * x) (T + tau * y)
        (B + tau * z) (G + tau * w) x y z w)) tau :=
  @unitary_radian_path_hasDerivAt

/-- Full frozen actual derivative type of G25. -/
example : ∀ (A T B G x y z w tau : ℝ),
  HasDerivAt
    (fun s : ℝ => unitaryCoordinates
      (unitaryRadianVelocity (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w))
    (unitaryCoordinates
      (unitaryRadianAcceleration (A + tau * x) (T + tau * y)
        (B + tau * z) (G + tau * w) x y z w)) tau :=
  @unitary_radian_velocity_hasDerivAt

/-- Full frozen vector-valued integral Taylor type. -/
example : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f v a : ℝ → E) (M : ℝ),
  (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (v t) t) →
  (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v (a t) t) →
  ContinuousOn a (Set.Icc (0 : ℝ) 1) →
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a t‖ ≤ M) →
  ‖f 1 - f 0 - v 0‖ ≤ M / 2 :=
  @QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.Calculus.unit_interval_taylor_bound

/-- The mixed-velocity first derivative is the actual nonzero complex matrix. -/
example : HasDerivAt
    (fun s : ℝ => unitaryCoordinates (unitaryRadianMatrix s s s s))
    (unitaryCoordinates (!![2 * Complex.I, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
  have hVelocity : unitaryRadianVelocity 0 0 0 0 1 1 1 1 =
      (!![2 * Complex.I, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unitaryRadianVelocity, radianPhase]
    all_goals ring
  simpa only [zero_add, mul_one, zero_mul, hVelocity] using
    unitary_radian_path_hasDerivAt 0 0 0 0 1 1 1 1 0

/-- All phase-angle cross terms occur in the actual second derivative. -/
example : HasDerivAt
    (fun s : ℝ => unitaryCoordinates (unitaryRadianVelocity s s s s 1 1 1 1))
    (unitaryCoordinates (!![-5, 4 * Complex.I; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
  have hAcceleration : unitaryRadianAcceleration 0 0 0 0 1 1 1 1 =
      (!![-5, 4 * Complex.I; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unitaryRadianAcceleration, radianPhase]
    all_goals ring
  simpa only [zero_add, mul_one, zero_mul, hAcceleration] using
    unitary_radian_velocity_hasDerivAt 0 0 0 0 1 1 1 1 0

/-- Zero velocity is allowed at arbitrary angles and points, including endpoints. -/
example (A T B G tau : ℝ) : HasDerivAt
    (fun _s : ℝ => unitaryCoordinates (unitaryRadianMatrix A T B G)) 0 tau := by
  have hZero : unitaryRadianVelocity A T B G 0 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitaryRadianVelocity]
  have hCoordinates : unitaryCoordinates (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := rfl
  simpa only [mul_zero, add_zero, hZero, hCoordinates] using
    unitary_radian_path_hasDerivAt A T B G 0 0 0 0 tau

/-- A nonzero complex vector quadratic curve attains the one-half Taylor bound. -/
example : let u := unitaryCoordinates (!![1, Complex.I; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ);
    ‖(1 : ℝ) ^ 2 • u - (0 : ℝ) ^ 2 • u - (2 * (0 : ℝ)) • u‖ ≤
      Real.sqrt 2 := by
  let u := unitaryCoordinates (!![1, Complex.I; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  have hNorm : ‖u‖ = Real.sqrt 2 := by
    rw [unitary_coordinates_norm]
    norm_num [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius, Fin.sum_univ_two, Complex.normSq_apply]
  have hf (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => s ^ 2 • u) ((2 * t) • u) t := by
    convert ((hasDerivAt_id t).pow 2).smul_const u using 1
    simp
  have hv (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => (2 * s) • u) ((2 : ℝ) • u) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).smul_const u
  have hBound (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖(2 : ℝ) • u‖ ≤ 2 * ‖u‖ := by
    norm_num [norm_smul, Real.norm_eq_abs]
  have h := QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.Calculus.unit_interval_taylor_bound (fun s : ℝ => s ^ 2 • u)
    (fun s : ℝ => (2 * s) • u) (fun _ : ℝ => (2 : ℝ) • u) (2 * ‖u‖)
    hf hv continuous_const.continuousOn hBound
  simpa only [hNorm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- The same vector Taylor theorem consumes a genuine zero-acceleration linear curve. -/
example (u : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ‖(1 : ℝ) • u - (0 : ℝ) • u - u‖ ≤ 0 := by
  have hf (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u
  have hv (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun _s : ℝ => u) 0 t := hasDerivAt_const t u
  have h := QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.Calculus.unit_interval_taylor_bound (fun s : ℝ => s • u)
    (fun _ : ℝ => u) (fun _ : ℝ => 0) 0 hf hv
    continuous_const.continuousOn (fun _t _ht => by simp)
  simpa only [zero_div] using h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_path_hasDerivAt
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_velocity_hasDerivAt
#print axioms QuantumAlgorithmDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.Calculus.unit_interval_taylor_bound

/-- The actual acceleration path is continuous in the Euclidean target. -/
example : ∀ (A T B G x y z w : ℝ),
    Continuous (fun s : ℝ => unitaryCoordinates
      (unitaryRadianAcceleration (A + s * x) (T + s * y)
        (B + s * z) (G + s * w) x y z w)) :=
  @unitary_radian_acceleration_continuous

/-- A nonzero mixed-velocity acceleration path supplies an actual continuous integrand. -/
example : Continuous (fun s : ℝ => unitaryCoordinates
    (unitaryRadianAcceleration s s s s 1 1 1 1)) := by
  simpa only [zero_add, mul_one] using
    unitary_radian_acceleration_continuous 0 0 0 0 1 1 1 1

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_acceleration_continuous

/-- The exact velocity norm formula binds all unrestricted base angles and speeds. -/
example : ∀ (A T B G x y z w : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (unitaryRadianVelocity A T B G x y z w) ^ 2 =
      2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 + w ^ 2 * Real.sin T ^ 2) :=
  @unitary_radian_velocity_frobenius_sq

/-- The exact acceleration norm formula retains every mixed phase/trigonometric term. -/
example : ∀ (A T B G x y z w : ℝ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (unitaryRadianAcceleration A T B G x y z w) ^ 2 =
      (((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2) * Real.cos T ^ 2 +
        4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) * Real.sin T ^ 2 +
        (((x + w) ^ 2 + y ^ 2) ^ 2 + ((x - w) ^ 2 + y ^ 2) ^ 2) * Real.sin T ^ 2 +
        4 * y ^ 2 * ((x + w) ^ 2 + (x - w) ^ 2) * Real.cos T ^ 2 :=
  @unitary_radian_acceleration_frobenius_sq

/-- The actual nonzero mixed first derivative has Frobenius square six. -/
example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (unitaryRadianVelocity 0 0 0 0 1 1 1 1) ^ 2 = 6 := by
  have h := unitary_radian_velocity_frobenius_sq 0 0 0 0 1 1 1 1
  norm_num at h
  exact h

/-- The actual nonzero mixed second derivative attains Frobenius square forty-two. -/
example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (unitaryRadianAcceleration 0 0 0 0 1 1 1 1) ^ 2 = 42 := by
  have h := unitary_radian_acceleration_frobenius_sq 0 0 0 0 1 1 1 1
  norm_num at h
  exact h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_velocity_frobenius_sq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_acceleration_frobenius_sq

/-- Bind the complete two-bound actual matrix Taylor contract. -/
example : ∀ (A T B G x y z w h : ℝ), 0 ≤ h →
    |x| ≤ h → |y| ≤ h → |z| ≤ h → |w| ≤ h →
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) -
        unitaryRadianMatrix A T B G) ≤ Real.sqrt 6 * h ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) -
        unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
      Real.sqrt 42 / 2 * h ^ 2 :=
  @unitary_radian_cell_taylor

/-- Actual nonzero mixed-angle displacement consumes both matrix bounds. -/
example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix 1 1 1 1 - unitaryRadianMatrix 0 0 0 0) ≤ Real.sqrt 6 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix 1 1 1 1 - unitaryRadianMatrix 0 0 0 0 -
        unitaryRadianVelocity 0 0 0 0 1 1 1 1) ≤ Real.sqrt 42 / 2 := by
  simpa only [zero_add, mul_one, one_pow] using
    unitary_radian_cell_taylor 0 0 0 0 1 1 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Zero-width cells remain valid at unrestricted angles with exactly zero remainder. -/
example (A T B G : ℝ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix A T B G - unitaryRadianMatrix A T B G) = 0 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (unitaryRadianMatrix A T B G - unitaryRadianMatrix A T B G -
        unitaryRadianVelocity A T B G 0 0 0 0) = 0 := by
  have h := unitary_radian_cell_taylor A T B G 0 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · exact le_antisymm (by simpa only [add_zero, mul_zero] using h.1)
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
  · exact le_antisymm (by simpa only [add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using h.2)
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)

/-- Completion blocks select the actual first two and last four indices. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) :
    completionBlockE H 1 1 = H 1 1 ∧ completionBlockB H 1 3 = H 1 5 ∧
    completionBlockC H 3 1 = H 5 1 ∧ completionBlockD H 3 3 = H 5 5 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_radian_cell_taylor

/-- Full frozen finite-cell and actual Taylor-cover type. -/
example : ∀ (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ),
  0 < N → 4 ∣ N → V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
  ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
  ∃ x y z w : ℝ,
    |x| ≤ Real.pi / (N : ℝ) ∧ |y| ≤ Real.pi / (N : ℝ) ∧
    |z| ≤ Real.pi / (N : ℝ) ∧ |w| ≤ Real.pi / (N : ℝ) ∧
    let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
    let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
    let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
    let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
    V = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - unitaryRadianMatrix A T B G) ≤
      Real.sqrt 6 * (Real.pi / (N : ℝ)) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (V - unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
      Real.sqrt 42 / 2 * (Real.pi / (N : ℝ)) ^ 2 :=
  @unitary_uniform_cell_taylor_cover

/-- Identity at N=4 consumes the actual finite indices, radian offsets and both bounds. -/
example : ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
  ∃ x y z w : ℝ,
    |x| ≤ Real.pi / 4 ∧ |y| ≤ Real.pi / 4 ∧
    |z| ≤ Real.pi / 4 ∧ |w| ≤ Real.pi / 4 ∧
    let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
    let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
    let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
    let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((1 : Matrix (Fin 2) (Fin 2) ℂ) - unitaryRadianMatrix A T B G) ≤
      Real.sqrt 6 * (Real.pi / 4) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
      Real.sqrt 42 / 2 * (Real.pi / 4) ^ 2 := by
  exact unitary_uniform_cell_taylor_cover 4 _ (by norm_num) (by norm_num) (one_mem _)

/-- Zero-diagonal at N=4 consumes the actual finite indices, radian offsets and both bounds. -/
example : ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
  ∃ x y z w : ℝ,
    |x| ≤ Real.pi / 4 ∧ |y| ≤ Real.pi / 4 ∧
    |z| ≤ Real.pi / 4 ∧ |w| ≤ Real.pi / 4 ∧
    let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
    let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
    let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
    let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = unitaryRadianMatrix (A + x) (T + y) (B + z) (G + w) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) - unitaryRadianMatrix A T B G) ≤
      Real.sqrt 6 * (Real.pi / 4) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) - unitaryRadianMatrix A T B G - unitaryRadianVelocity A T B G x y z w) ≤
      Real.sqrt 42 / 2 * (Real.pi / 4) ^ 2 := by
  have hUnit : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  exact unitary_uniform_cell_taylor_cover 4 _ (by norm_num) (by norm_num) hUnit

/-- Full frozen three-piece projection decomposition and Pythagoras type. -/
example : ∀ (Z P Q : Matrix (Fin 4) (Fin 4) ℂ),
    Pᴴ = P → P * P = P → Qᴴ = Q → Q * Q = Q →
    let ZB := Z * P
    let ZC := Q * Z * (1 - P)
    let ZK := (1 - Q) * Z * (1 - P)
    Z = ZB + ZC + ZK ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZB ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZC ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ZK ^ 2 :=
  @comparison_projection_pythagoras

private def projectionRegressionP : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

private noncomputable def projectionRegressionQ : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if (i.val = 0 ∨ i.val = 2) ∧ (j.val = 0 ∨ j.val = 2) then 1/2 else 0

private def projectionRegressionZ : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i.val = j.val then 1 + Complex.I else 0

/-- Noncommuting projections and nonzero complex entries exercise all three pieces. -/
example : projectionRegressionP * projectionRegressionQ ≠
      projectionRegressionQ * projectionRegressionP ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius projectionRegressionZ ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (projectionRegressionZ * projectionRegressionP) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (projectionRegressionQ * projectionRegressionZ * (1 - projectionRegressionP)) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          ((1 - projectionRegressionQ) * projectionRegressionZ * (1 - projectionRegressionP)) ^ 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (projectionRegressionZ * projectionRegressionP) ^ 2 = 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (projectionRegressionQ * projectionRegressionZ * (1 - projectionRegressionP)) ^ 2 = 1 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      ((1 - projectionRegressionQ) * projectionRegressionZ * (1 - projectionRegressionP)) ^ 2 = 5 := by
  have hP : projectionRegressionPᴴ = projectionRegressionP := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [projectionRegressionP, Matrix.conjTranspose_apply]
  have hQ : projectionRegressionQᴴ = projectionRegressionQ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [projectionRegressionQ, Matrix.conjTranspose_apply]
  have hPP : projectionRegressionP * projectionRegressionP = projectionRegressionP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projectionRegressionP, Matrix.mul_apply, Fin.sum_univ_four]
  have hQQ : projectionRegressionQ * projectionRegressionQ = projectionRegressionQ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projectionRegressionQ, Matrix.mul_apply, Fin.sum_univ_four, Fin.coe_ofNat_eq_mod]
    all_goals decide
  have h := comparison_projection_pythagoras projectionRegressionZ
    projectionRegressionP projectionRegressionQ hP hPP hQ hQQ
  refine ⟨?_, h.2, ?_, ?_, ?_⟩
  · intro hCommute
    have hEntry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 2) hCommute
    norm_num [projectionRegressionP, projectionRegressionQ, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.coe_ofNat_eq_mod] at hEntry
    simp [-Fin.val_eq_zero_iff] at hEntry
  all_goals
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
    simp [projectionRegressionZ, projectionRegressionP, projectionRegressionQ,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.ext_iff, Fin.coe_ofNat_eq_mod, -Fin.val_eq_zero_iff]
    norm_num [Complex.normSq_apply]

/-- Degenerate projections retain the exact decomposition for an arbitrary matrix. -/
example (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 := by
  have h := comparison_projection_pythagoras Z 1 0 (by simp) (by simp) (by simp) (by simp)
  simpa only [sub_self, zero_mul, mul_zero, mul_one, sub_zero, one_mul] using h.2

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_uniform_cell_taylor_cover
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.comparison_projection_pythagoras

/-- The full-domain chord API used by the upcoming seed displacement bridge. -/
example : ∀ (t : ℝ), ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  intro t
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

/-- Actual seed block definitions preserve the fixed entries and shared indexing. -/
example (a : ℂ) (b c : Fin 4 → ℂ) :
    seedBlockE a 0 1 = 1 ∧ seedBlockE a 1 1 = a ∧
    seedBlockB b 0 3 = 1 ∧ seedBlockB b 1 3 = b 3 ∧
    seedBlockC c 3 0 = 1 ∧ seedBlockC c 3 1 = c 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Full frozen G34 type, including all actual matrix outputs. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  let E := completionBlockE H
  let B := completionBlockB H
  let C := completionBlockC H
  let D := completionBlockD H
  Eᴴ * E + Cᴴ * C = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  Bᴴ * B + Dᴴ * D = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
  E * Eᴴ + B * Bᴴ = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  C * Cᴴ + D * Dᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
  D * Bᴴ = -(C * Eᴴ) ∧ Cᴴ * D = -(Eᴴ * B) :=
  @completion_actual_block_grams

/-- Full frozen G35 type, including all actual matrix outputs. -/
example : ∀ (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ),
  Complex.normSq a = 1 → (∀ j, Complex.normSq (b j) = 1) →
  (∀ j, Complex.normSq (c j) = 1) →
  let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' := fun j => b j * Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' := fun j => c j * Complex.exp (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
  QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a' - seedBlockE a) ^ 2 +
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b' - seedBlockB b) ^ 2 +
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c' - seedBlockC c) ^ 2 ≤
      ∑ k, s k ^ 2 :=
  @seed_block_displacement_sq_bound

/-- The full endpoint remains exactly three complete bases exist and four do not. -/
example : MUB6CompleteClaim ↔
    ((∃ b : Fin 3 → Basis6, BasisMUBFamily b) ∧
      ¬ ∃ b : Fin 4 → Basis6, BasisMUBFamily b) := Iff.rfl

/-- Repeating an arbitrary actual basis cannot satisfy the unbiased-family model. -/
example (a : Basis6) : ¬ BasisMUBFamily (fun _ : Fin 2 => a) := by
  intro h
  have hSelf := h 0 1 (by decide) 0 0
  change Complex.normSq (inner ℂ (a 0) (a 0)) = (1 / 6 : ℝ) at hSelf
  rw [a.inner_eq_ite] at hSelf
  norm_num at hSelf

/-- Nine half-turn phase inputs produce nonzero displacement in all three actual blocks. -/
example :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE (-1) - seedBlockE 1) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (seedBlockB (fun _ => -1) - seedBlockB (fun _ => 1)) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (seedBlockC (fun _ => -1) - seedBlockC (fun _ => 1)) ^ 2 = 36 ∧
    (36 : ℝ) ≤ 9 * Real.pi ^ 2 := by
  have hPi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h := seed_block_displacement_sq_bound 1 (fun _ => 1) (fun _ => 1)
    (fun _ => Real.pi) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  have hActual :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE (-1) - seedBlockE 1) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (seedBlockB (fun _ => -1) - seedBlockB (fun _ => 1)) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (seedBlockC (fun _ => -1) - seedBlockC (fun _ => 1)) ^ 2 ≤ 9 * Real.pi ^ 2 := by
    simpa only [hPi, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using h
  have hSquare :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE (-1) - seedBlockE 1) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (seedBlockB (fun _ => -1) - seedBlockB (fun _ => 1)) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (seedBlockC (fun _ => -1) - seedBlockC (fun _ => 1)) ^ 2 = 36 := by
    norm_num [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, seedBlockE, seedBlockB, seedBlockC,
      Matrix.sub_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  exact ⟨hSquare, by rwa [hSquare] at hActual⟩

/-- Full-turn phases spend all nine input energies while the actual blocks return to the center. -/
example :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE 1 - seedBlockE 1) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (seedBlockB (fun _ => 1) - seedBlockB (fun _ => 1)) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (seedBlockC (fun _ => 1) - seedBlockC (fun _ => 1)) ^ 2 ≤ 9 * (2 * Real.pi) ^ 2 := by
  have hTurn : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have h := seed_block_displacement_sq_bound 1 (fun _ => 1) (fun _ => 1)
    (fun _ => 2 * Real.pi) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  simpa only [hTurn, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] using h

/-- Zero phase displacement is allowed at every unit-modulus seed center. -/
example (a : ℂ) (b c : Fin 4 → ℂ) (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1) (hc : ∀ j, Complex.normSq (c j) = 1) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a - seedBlockE a) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b - seedBlockB b) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c - seedBlockC c) ^ 2 ≤ 0 := by
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
    seed_block_displacement_sq_bound a b c (fun _ => 0) ha hb hc


private noncomputable def blockRegressionH6 : Matrix (Fin 6) (Fin 6) ℂ :=
  (Real.sqrt 6 : ℝ) • (Equiv.swap (1 : Fin 6) 2).permMatrix ℂ

private def blockRegressionFrame : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

/-- A whole six-dimensional Gram yields an actual nonzero compression deficit.
The input is a scaled permutation, so this tests the structural bridge without
assuming the extracted block Gram or imposing flat entries. -/
example :
    let Y := blockRegressionFrameᴴ * completionBlockD blockRegressionH6 * blockRegressionFrame
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re = 6 := by
  have hSqrt : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hPermColumn :
      ((Equiv.swap (1 : Fin 6) 2).permMatrix ℂ)ᴴ *
        (Equiv.swap (1 : Fin 6) 2).permMatrix ℂ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hPermRow :
      (Equiv.swap (1 : Fin 6) 2).permMatrix ℂ *
        ((Equiv.swap (1 : Fin 6) 2).permMatrix ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hColumn : blockRegressionH6ᴴ * blockRegressionH6 =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    simp only [blockRegressionH6, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSqrt, hPermColumn]
  have hRow : blockRegressionH6 * blockRegressionH6ᴴ =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    simp only [blockRegressionH6, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSqrt, hPermRow]
  have hFrame : blockRegressionFrameᴴ * blockRegressionFrame = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [blockRegressionFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four]
  have hBlocks := completion_actual_block_grams blockRegressionH6 hColumn hRow
  have hDeficit := completion_deficit_gram (completionBlockB blockRegressionH6)
    (completionBlockD blockRegressionH6) blockRegressionFrame blockRegressionFrame
    hFrame hFrame hBlocks.2.1
  refine ⟨hDeficit.2.1, ?_⟩
  have hY : blockRegressionFrameᴴ * completionBlockD blockRegressionH6 *
      blockRegressionFrame = (!![0, 0; 0, (Real.sqrt 6 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [blockRegressionFrame, completionBlockD, blockRegressionH6,
        Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Equiv.swap_apply_def, Fin.ext_iff, Fin.val_natAdd, Fin.coe_ofNat_eq_mod,
        -Fin.val_eq_zero_iff]
  rw [hY]
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
    ← Complex.ofReal_mul, hSqrt]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_actual_block_grams
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_block_displacement_sq_bound

end QuantumAlgorithm.Tests.MUB6DirectionCertificateRegression
