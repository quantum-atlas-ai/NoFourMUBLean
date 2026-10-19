import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedCenterOperatorNorm

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6SeedOffsetNormRegression

example : ∀ z : ℂ,
    ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      !![0, z; star z, 0]‖ = 2 + ‖z‖ := @seed_shifted_offdiagonal_operator_norm

example : ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    !![0, (0 : ℂ); star (0 : ℂ), 0]‖ = 2 := by
  simpa only [norm_zero, add_zero] using seed_shifted_offdiagonal_operator_norm 0

example : ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    !![0, Complex.I; star Complex.I, 0]‖ = 3 := by
  simpa only [Complex.norm_I, show (2 : ℝ) + 1 = 3 by norm_num] using
    seed_shifted_offdiagonal_operator_norm Complex.I

/-- The wrapper accepts an actual non-unit input of norm five. -/
example : ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    !![0, (3 + 4 * Complex.I); star (3 + 4 * Complex.I), 0]‖ = 7 := by
  have hn : ‖(3 + 4 * Complex.I : ℂ)‖ = (5 : ℝ) := by
    have hsq : ‖(3 + 4 * Complex.I : ℂ)‖ ^ 2 = 25 := by
      rw [Complex.sq_norm]
      norm_num [Complex.normSq]
    nlinarith [norm_nonneg (3 + 4 * Complex.I : ℂ)]
  simpa only [hn, show (2 : ℝ) + 5 = 7 by norm_num] using
    seed_shifted_offdiagonal_operator_norm (3 + 4 * Complex.I)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_shifted_offdiagonal_operator_norm
end QuantumAlgorithm.Tests.MUB6SeedOffsetNormRegression
