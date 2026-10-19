import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedColumnFrameInverseNorm
import QatlasOpenQuestionTests.MUB6SeedInverseRegression

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.Tests.MUB6SeedInverseRegression
namespace QuantumAlgorithm.Tests.MUB6SeedInverseNormRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

example : ∀ (p : Fin 4 → ℂ),
  (∀ i, Complex.normSq (p i) = 1) →
  ‖(∑ i : Fin 4, p i)‖ < 4 →
  let S : ℂ := ∑ i : Fin 4, p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  ‖G‖ = 1 / Real.sqrt (4 - ‖S‖) := @seed_column_frame_inverse_operator_norm

/-- Exact norm of the same actual Gram inverse, with zero phase sum. -/
example : ‖M p0 * ((M p0)ᴴ * M p0)⁻¹‖ = (1 / 2 : ℝ) := by
  have hn := seed_column_frame_inverse_operator_norm p0 p0_unit p0_gap
  have hg := (seed_column_frame_explicit_inverse p0 p0_unit p0_gap).2.2.2.2.1
  change _ = M p0 * ((M p0)ᴴ * M p0)⁻¹ at hg
  rw [← hg]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [p0, Fin.sum_univ_four, h4] using hn

/-- Nonreal sum 3+i, gap 4-sqrt10, and both actual inverse columns. -/
example :
    ‖M pi * ((M pi)ᴴ * M pi)⁻¹‖ = 1 / Real.sqrt (4 - Real.sqrt 10) ∧
    (M pi * ((M pi)ᴴ * M pi)⁻¹) 3 0 = (1 - Complex.I) / 2 ∧
    (M pi * ((M pi)ᴴ * M pi)⁻¹) 3 1 = (-1 + Complex.I) / 2 := by
  have hs : ‖∑ i : Fin 4, pi i‖ = Real.sqrt 10 := by
    rw [Complex.norm_def]
    norm_num [pi, Fin.sum_univ_four, Complex.normSq]
  have hn := seed_column_frame_inverse_operator_norm pi pi_unit pi_gap
  have hg := (seed_column_frame_explicit_inverse pi pi_unit pi_gap).2.2.2.2.1
  change _ = M pi * ((M pi)ᴴ * M pi)⁻¹ at hg
  refine ⟨?_, pi_inverse_entries.1, pi_inverse_entries.2.1⟩
  rw [← hg]
  simpa only [hs] using hn

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_column_frame_inverse_operator_norm
end QuantumAlgorithm.Tests.MUB6SeedInverseNormRegression
