module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PhaseTaylor
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- An exact five-term phase sum gives its seed linear equation and an
explicit Taylor remainder. The phase radius enters only through its square. -/
theorem seed_phase_sum_equation
    (p : Fin 5 → ℂ) (t : Fin 5 → ℝ) (Rs : ℝ)
    (hUnit : ∀ k, Complex.normSq (p k) = 1)
    (hPhase : (∑ k, t k ^ 2) ≤ Rs ^ 2)
    (hExact :
      1 + (∑ k, p k * Complex.exp (Complex.I * (t k : ℂ))) = 0) :
    ∃ rho : ℂ,
      (1 + (∑ k, p k)) / Complex.I +
          (∑ k, p k * (t k : ℂ)) + rho = 0 ∧
        Complex.normSq rho ≤ (Rs ^ 2 / 2) ^ 2 := by
  let e : Fin 5 → ℂ := fun k =>
    Complex.exp (Complex.I * (t k : ℂ)) - 1 -
      Complex.I * (t k : ℂ)
  let W : ℂ := ∑ k, p k * e k
  have hNormP (k : Fin 5) : ‖p k‖ = 1 := by
    have hSquare : ‖p k‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hUnit k]
    nlinarith [norm_nonneg (p k)]
  have hW : ‖W‖ ≤ Rs ^ 2 / 2 := by
    calc
      ‖W‖ ≤ ∑ k, ‖p k * e k‖ := norm_sum_le _ _
      _ ≤ ∑ k, t k ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, hNormP k, one_mul]
        exact phase_taylor_remainder (t k)
      _ = (∑ k, t k ^ 2) / 2 := by
        rw [Finset.sum_div]
      _ ≤ Rs ^ 2 / 2 :=
        div_le_div_of_nonneg_right hPhase (by norm_num)
  have hNumerator :
      (1 + (∑ k, p k)) +
          Complex.I * (∑ k, p k * (t k : ℂ)) + W =
        1 + (∑ k, p k * Complex.exp (Complex.I * (t k : ℂ))) := by
    calc
      _ = 1 + (∑ k,
          (p k + Complex.I * (p k * (t k : ℂ)) + p k * e k)) := by
        dsimp [W]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        ring
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        dsimp [e]
        ring
  refine ⟨W / Complex.I, ?_, ?_⟩
  · calc
      _ = ((1 + (∑ k, p k)) +
          Complex.I * (∑ k, p k * (t k : ℂ)) + W) / Complex.I := by
        field_simp [Complex.I_ne_zero]
      _ = 0 := by
        rw [hNumerator, hExact, zero_div]
  · have hRhoNorm : ‖W / Complex.I‖ ≤ Rs ^ 2 / 2 := by
      simpa only [norm_div, Complex.norm_I, div_one] using hW
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hRhoNorm 2

end QatlibDev.OpenQuestions.MUB6
