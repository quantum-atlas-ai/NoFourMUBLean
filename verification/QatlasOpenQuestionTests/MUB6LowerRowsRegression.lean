import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionLowerRowsOperatorNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FourBasisDephasing
import QatlasOpenQuestionTests.MUB6CompletionFixture

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6LowerRowsRegression

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
  R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    ‖R‖ = Real.sqrt 6 := @completion_lower_rows_operator_norm

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
  let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
  R.submatrix id (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6) =
    Matrix.fromCols (completionBlockC H) (completionBlockD H) := @completion_lower_rows_block_partition

private noncomputable def scaledIdentity : Matrix (Fin 6) (Fin 6) ℂ :=
  (Real.sqrt 6 : ℝ) • 1

private theorem scaledIdentity_row_gram :
    scaledIdentity * scaledIdentityᴴ =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  simp only [scaledIdentity, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- An actual scaled identity has non-unit-modulus entries; only its row Gram
is needed for the exact joint row norm. -/
example :
    let R : Matrix (Fin 4) (Fin 6) ℂ := scaledIdentity.submatrix (Fin.natAdd 2) id
    R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ ‖R‖ = Real.sqrt 6 :=
  completion_lower_rows_operator_norm scaledIdentity scaledIdentity_row_gram

/-- Both C and D blocks of the certified nonreal Hadamard are retained
by the exact partition interface; the joint norm comes from its actual row Gram. -/
example :
    let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
    (R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ ‖R‖ = Real.sqrt 6) ∧
    R.submatrix id (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6) =
      Matrix.fromCols (completionBlockC H) (completionBlockD H) :=
  ⟨completion_lower_rows_operator_norm _
      QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram,
    completion_lower_rows_block_partition _⟩

/-- Start with the original four complete bases and consume G45's actual
row Gram; no lower-row norm or matrix partition is assumed. -/
example (bs : Fin 4 → Basis6) (hbs : BasisMUBFamily bs) :
    ∃ (H : Matrix (Fin 6) (Fin 6) ℂ) (bs' : Fin 4 → Basis6),
      BasisMUBFamily bs' ∧ bs' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
      H = (Real.sqrt 6 : ℝ) •
        basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (bs' 1) ∧
      let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
      (R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ ‖R‖ = Real.sqrt 6) ∧
      R.submatrix id (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6) =
        Matrix.fromCols (completionBlockC H) (completionBlockD H) := by
  rcases four_basis_dephased_hadamard_representation bs hbs with
    ⟨_, hRow, _, _, _, _, hH, _, _, bs', hFamily, hStandard, hCoords⟩
  let H0 : Matrix (Fin 6) (Fin 6) ℂ :=
    (Real.sqrt 6 : ℝ) • basisCoordinateMatrix (bs 0) (bs 1)
  let H : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.diagonal (fun i => (starRingEnd ℂ) (H0 i 0)) * H0 *
      Matrix.diagonal (fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j))
  refine ⟨H, bs', hFamily, hStandard, ?_, ?_⟩
  · rw [hCoords]
    exact hH
  · exact ⟨completion_lower_rows_operator_norm H hRow,
      completion_lower_rows_block_partition H⟩

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_lower_rows_operator_norm
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_lower_rows_block_partition

end QuantumAlgorithm.Tests.MUB6LowerRowsRegression
