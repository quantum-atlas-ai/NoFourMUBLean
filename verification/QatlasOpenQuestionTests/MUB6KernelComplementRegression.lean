import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ColumnFrameKernelComplement
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.HadamardSeedExtraction
import QatlasOpenQuestionTests.MUB6SeedInverseRegression
import QatlasOpenQuestionTests.MUB6ComparisonPiecesRegression
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.Tests.MUB6ComparisonPiecesRegression
namespace QuantumAlgorithm.Tests.MUB6KernelComplementRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

example : ∀ (M : Matrix (Fin 4) (Fin 2) ℂ),
  IsUnit (Mᴴ * M).det →
  ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
    Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Mᴴ * K = 0 ∧
    (M * (Mᴴ * M)⁻¹) * Mᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := @column_frame_kernel_complement_exists
example : ∀ (M G K : Matrix (Fin 4) (Fin 2) ℂ),
  G = M * (Mᴴ * M)⁻¹ →
  Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  Mᴴ * K = 0 →
  G * Mᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := @column_frame_kernel_complement_of_certificates

private def N : Matrix (Fin 4) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, 1; 0, 0; 0, 0]
private theorem N_gram : Nᴴ * N = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Complex.I_sq]
private theorem N_kernel : Nᴴ * J2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]

/-- Conditional bridge uses a separately certified K and a nonreal frame. -/
example : N * Nᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - J2 * J2ᴴ := by
  have hg : N = N * (Nᴴ * N)⁻¹ := by rw [N_gram]; simp
  exact column_frame_kernel_complement_of_certificates N N J2 hg N_gram J2_gram N_kernel

/-- The full existence theorem supplies every certificate for a nonreal frame. -/
example : ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
    Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ Nᴴ * K = 0 ∧
    (N * (Nᴴ * N)⁻¹) * Nᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  apply column_frame_kernel_complement_exists
  rw [N_gram]
  simp

/-- A genuine G49 nonreal seed supplies the actual determinant prerequisite. -/
example :
    let M := QuantumAlgorithm.Tests.MUB6SeedInverseRegression.M
      QuantumAlgorithm.Tests.MUB6SeedInverseRegression.pi
    ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
      Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ Mᴴ * K = 0 ∧
      (M * (Mᴴ * M)⁻¹) * Mᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  apply column_frame_kernel_complement_exists
  exact (seed_column_frame_explicit_inverse
    QuantumAlgorithm.Tests.MUB6SeedInverseRegression.pi
    QuantumAlgorithm.Tests.MUB6SeedInverseRegression.pi_unit
    QuantumAlgorithm.Tests.MUB6SeedInverseRegression.pi_gap).2.2.2.1

/-- The zero frame fails the prerequisite; no kernel constructor is invoked. -/
example : ¬ IsUnit (((0 : Matrix (Fin 4) (Fin 2) ℂ)ᴴ * (0 : Matrix (Fin 4) (Fin 2) ℂ)).det) := by
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul]
  rw [Matrix.det_zero (inferInstance : Nonempty (Fin 2))]
  simp

private theorem actual_sum_gap (a : ℂ) (p : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1) (hSum : 1 + a + ∑ i, p i = 0) :
    ‖∑ i : Fin 4, p i‖ < 4 := by
  have haN : ‖a‖ = 1 := by
    have hs : ‖a‖ ^ 2 = 1 := by rw [Complex.sq_norm, ha]
    nlinarith [norm_nonneg a]
  have he : ∑ i : Fin 4, p i = -(1 + a) := by linear_combination hSum
  rw [he, norm_neg]
  have h2 : ‖(1 : ℂ) + a‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, haN]; norm_num
  exact h2.trans_lt (by norm_num)

/-- Actual dephased H produces the gap and Gram unit, then a genuine K.
Neither the seed equation nor a desired projector is an input to this flow. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hUnit : ∀ i j, Complex.normSq (H i j) = 1)
    (hFirstRow : ∀ j, H 0 j = 1) (hFirstColumn : ∀ i, H i 0 = 1) :
    let p := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    let M : Matrix (Fin 4) (Fin 2) ℂ := fun i j => if j = 0 then 1 else p i
    ∃ K : Matrix (Fin 4) (Fin 2) ℂ,
      Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ Mᴴ * K = 0 ∧
      (M * (Mᴴ * M)⁻¹) * Mᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  have h := dephased_hadamard_seed_extraction H hColumn hRow hUnit hFirstRow hFirstColumn
  have hg := actual_sum_gap (H 1 1) (fun i : Fin 4 => H (Fin.natAdd 2 i) 1)
    h.1 h.2.2.2.2.2.2.2
  apply column_frame_kernel_complement_exists
  exact (seed_column_frame_explicit_inverse _ h.2.2.1 hg).2.2.2.1

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.column_frame_kernel_complement_exists
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.column_frame_kernel_complement_of_certificates
end QuantumAlgorithm.Tests.MUB6KernelComplementRegression
