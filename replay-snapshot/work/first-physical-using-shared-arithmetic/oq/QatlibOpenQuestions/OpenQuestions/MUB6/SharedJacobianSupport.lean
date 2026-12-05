module

public import QatlibOpenQuestions.OpenQuestions.MUB6.DirectionSupport
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- Transpose the entire twenty-equation direction before splitting the seed
ball and angle box coordinates, so cancellation between equations is retained. -/
theorem shared_jacobian_support_bound
    (A : Matrix (Fin 20) (Fin 13) ℝ) (y : Fin 20 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h : ℝ)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k, |theta k| ≤ h) :
    -(y ⬝ᵥ (A *ᵥ Fin.append s theta)) ≤
      Rs * Real.sqrt (∑ k : Fin 9, (y ᵥ* A) (Fin.castAdd 4 k) ^ 2) +
        h * (∑ k : Fin 4, |(y ᵥ* A) (Fin.natAdd 9 k)|) := by
  rw [Matrix.dotProduct_mulVec]
  have hSplit : (y ᵥ* A) ⬝ᵥ Fin.append s theta =
      (∑ k : Fin 9, (y ᵥ* A) (Fin.castAdd 4 k) * s k) +
        (∑ k : Fin 4, (y ᵥ* A) (Fin.natAdd 9 k) * theta k) := by
    exact (by
      simpa only [Fin.append_left, Fin.append_right] using!
        Fin.sum_univ_add (a := 9) (b := 4)
          (fun k => (y ᵥ* A) k * Fin.append s theta k))
  rw [hSplit]
  exact shared_linear_support_bound
    (fun k => (y ᵥ* A) (Fin.castAdd 4 k)) s
    (fun k => (y ᵥ* A) (Fin.natAdd 9 k)) theta Rs h hRs hSeed hTheta

end QatlibDev.OpenQuestions.MUB6
