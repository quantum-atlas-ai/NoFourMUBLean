module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Basic

/-! Finite rational matrix-power observations under a transpose intertwining.

-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.Foundations.LinearAlgebra.MatrixPowerObservation

open scoped Matrix

@[expose] public section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An intertwining with a transposed kernel identifies the annealed moment
with the diagonal entry when the initial row and column are dual to a point. -/
theorem moment_eq_return (K R H : Matrix α α ℚ) (π : α → ℚ) (x : α) (m : ℕ)
    (hK : K * H = H * R.transpose)
    (hcol : ∀ i, H i x = 1)
    (hrow : π ᵥ* H = Pi.single x 1) :
    (π ᵥ* (K ^ m)) ⬝ᵥ (fun _ : α => 1) = (R ^ m) x x := by
  have hpow (n : ℕ) : K ^ n * H = H * R.transpose ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ K, mul_assoc, hK, ← mul_assoc, ih, mul_assoc, pow_succ]
  have hm := congrArg (fun v : α → ℚ => v x)
    (show (π ᵥ* (K ^ m)) ᵥ* H = (Pi.single x 1) ᵥ* R.transpose ^ m by
      rw [Matrix.vecMul_vecMul, hpow, ← Matrix.vecMul_vecMul, hrow])
  rw [Matrix.single_one_vecMul] at hm
  simpa [Matrix.vecMul, Matrix.row, dotProduct, hcol, ← Matrix.transpose_pow] using hm

end
end QatlibOpenQuestions.Foundations.LinearAlgebra.MatrixPowerObservation
