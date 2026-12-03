module

public import QatlibOpenQuestions.OpenQuestions.MUB6.CompletionBlockGrams
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

private theorem completion_gram_order_bound
    (B : Matrix (Fin 2) (Fin 4) ℂ) (D : Matrix (Fin 4) (Fin 4) ℂ)
    (hGram : Bᴴ * B + Dᴴ * D =
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    0 ≤ Dᴴ * D ∧ Dᴴ * D ≤ (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hDeficit :
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          Dᴴ * D = Bᴴ * B := by
    rw [← hGram, add_sub_cancel_right]
  constructor
  · exact (Matrix.nonneg_iff_posSemidef (n := Fin 4) (𝕜 := ℂ)).mpr
      (Matrix.posSemidef_conjTranspose_mul_self D)
  · rw [Matrix.le_iff, hDeficit]
    exact Matrix.posSemidef_conjTranspose_mul_self B

private theorem completion_norm_from_order
    (D : Matrix (Fin 4) (Fin 4) ℂ)
    (hNonneg : 0 ≤ Dᴴ * D)
    (hLe : Dᴴ * D ≤ (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    ‖D‖ ≤ Real.sqrt 6 := by
  letI : CStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ) := {}
  letI : NonUnitalCStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ) :=
    CStarAlgebra.toNonUnitalCStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ)
  have hNorm : ‖Dᴴ * D‖ ≤ ‖(6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (A := Matrix (Fin 4) (Fin 4) ℂ)
      (a := Dᴴ * D) (b := (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) hLe hNonneg
  have hSquare : ‖D‖ ^ 2 ≤ (6 : ℝ) := by
    calc
      ‖D‖ ^ 2 = ‖Dᴴ * D‖ := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ ≤ ‖(6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)‖ := hNorm
      _ = 6 := by simp [norm_smul]
  exact Real.le_sqrt_of_sq_le hSquare

/-- The actual lower-right completion block has L2 operator norm at most `sqrt 6`. -/
theorem completion_block_operator_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    ‖completionBlockD H‖ ≤ Real.sqrt 6 := by
  have hGram : (completionBlockB H)ᴴ * completionBlockB H +
      (completionBlockD H)ᴴ * completionBlockD H =
        (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    (completion_actual_block_grams H hColumn hRow).2.1
  have hOrder : 0 ≤ (completionBlockD H)ᴴ * completionBlockD H ∧
      (completionBlockD H)ᴴ * completionBlockD H ≤
        (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    completion_gram_order_bound (completionBlockB H) (completionBlockD H) hGram
  exact completion_norm_from_order (completionBlockD H) hOrder.1 hOrder.2

end QatlibDev.OpenQuestions.MUB6
