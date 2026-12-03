module

public import QatlibOpenQuestions.OpenQuestions.MUB6.CompletionBlockData
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- The last four actual rows inherit the whole row Gram, and their joint
L2 operator norm is exactly `sqrt 6`. Only the actual row Gram is needed. -/
theorem completion_lower_rows_operator_norm
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
    R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      ‖R‖ = Real.sqrt 6 := by
  let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
  change R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    ‖R‖ = Real.sqrt 6
  have hGram : R * Rᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    have he := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ =>
        M (Fin.natAdd 2 i) (Fin.natAdd 2 j)) hRow
    simpa only [R, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
      Matrix.one_apply, Fin.natAdd_inj] using he
  have hNormGram := Matrix.l2_opNorm_conjTranspose_mul_self Rᴴ
  rw [Matrix.conjTranspose_conjTranspose, hGram,
    Matrix.l2_opNorm_conjTranspose] at hNormGram
  have hScalarNorm :
      ‖(6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)‖ = 6 := by
    simp [norm_smul]
  rw [hScalarNorm] at hNormGram
  have hSquare : ‖R‖ ^ 2 = 6 := by
    simpa only [pow_two] using hNormGram.symm
  refine ⟨hGram, ?_⟩
  exact (Real.sqrt_sq (norm_nonneg R)).symm.trans
    (congrArg Real.sqrt hSquare)

/-- Reindexing the columns of the actual lower rows by the exact `2 + 4`
partition gives the existing actual C and D blocks in their original order. -/
theorem completion_lower_rows_block_partition
    (H : Matrix (Fin 6) (Fin 6) ℂ) :
    let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
    R.submatrix id (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6) =
      Matrix.fromCols (completionBlockC H) (completionBlockD H) := by
  dsimp only
  ext i j
  cases j with
  | inl j => rfl
  | inr j => rfl

end QatlibDev.OpenQuestions.MUB6
