module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false

namespace Qatlib.FrequencyGraphMatrixCandidate
section
open scoped Matrix.Norms.L2Operator
open Matrix


theorem diagonal_bound (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 2) (hy : 0 ≤ y) (hy1 : y ≤ 2) :
    ‖Matrix.diagonal (fun b : Bool => if b then (y : ℂ) else (x : ℂ))‖ ≤ 2 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
  intro b
  cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx,abs_of_nonneg hy] using (by first | exact hx1 | exact hy1)

end
end Qatlib.FrequencyGraphMatrixCandidate
