import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CornerOutputMatrix
open Matrix

/-- Interpret the exact integer coefficients with their common real denominator. -/
noncomputable def real_matrix {ι κ : Type*} (A : Matrix ι κ ℤ) (d : ℤ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => (A i j : ℝ) / (d : ℝ)

/-- Multiplying the integer tables and scale factors implements the same real map. -/
theorem real_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) (d e : ℤ) :
    real_matrix A d * real_matrix B e = real_matrix (A * B) (d * e) := by
  ext i j
  simp only [real_matrix, Matrix.of_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _

/-- Convert the coefficient table into a continuous map of the actual Euclidean vectors. -/
noncomputable def action {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Output weighting commutes with evaluating the Gram projection. -/
theorem action_mul {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    action A (action B x) = action (A * B) x := by
  apply PiLp.ext
  intro i
  change (A *ᵥ (B *ᵥ (fun j => x j))) i = ((A * B) *ᵥ (fun j => x j)) i
  rw [Matrix.mulVec_mulVec]

run_cmd do
  for decl in [``real_mul, ``action_mul] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CornerOutputMatrix
