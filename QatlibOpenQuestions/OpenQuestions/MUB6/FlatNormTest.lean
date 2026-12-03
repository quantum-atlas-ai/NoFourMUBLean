module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- Every entry of a feasible flat completion must obey the reverse-triangle
norm test, with the same total squared displacement bound. -/
theorem flat_norm_test {ι : Type} [Fintype ι] (D Z : ι → ℂ) (z2 : ℝ)
    (hFlat : ∀ i, Complex.normSq (D i + Z i) = 1)
    (hDisplacement : (∑ i, Complex.normSq (Z i)) ≤ z2) :
    (∑ i, (‖D i‖ - 1) ^ 2) ≤ z2 := by
  apply le_trans (Finset.sum_le_sum ?_) hDisplacement
  intro i _
  have hNorm : ‖D i + Z i‖ = 1 := by
    have hSquare : ‖D i + Z i‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hFlat i]
    nlinarith [norm_nonneg (D i + Z i)]
  have hReverse : |‖D i‖ - 1| ≤ ‖Z i‖ := by
    simpa only [hNorm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] using
      abs_norm_sub_norm_le (D i) (D i + Z i)
  have hSquare := pow_le_pow_left₀ (abs_nonneg (‖D i‖ - 1)) hReverse 2
  simpa only [sq_abs, Complex.sq_norm] using hSquare

end QatlibDev.OpenQuestions.MUB6
