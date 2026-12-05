module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- The quadratic contribution to a flatness separator only requires an
upper bound on the negative part of each real weight. -/
theorem negative_weight_quadratic_bound {ι : Type} [Fintype ι]
    (y : ι → ℝ) (Z : ι → ℂ) (m z2 : ℝ)
    (hm : 0 ≤ m) (hy : ∀ i, -y i ≤ m)
    (hZ : (∑ i, Complex.normSq (Z i)) ≤ z2) :
    -(∑ i, y i * Complex.normSq (Z i)) / 2 ≤ m * z2 / 2 := by
  have hWeighted : -(∑ i, y i * Complex.normSq (Z i)) ≤ m * z2 := by
    calc
      -(∑ i, y i * Complex.normSq (Z i)) =
          ∑ i, (-y i) * Complex.normSq (Z i) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      _ ≤ ∑ i, m * Complex.normSq (Z i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hy i) (Complex.normSq_nonneg (Z i))
      _ = m * (∑ i, Complex.normSq (Z i)) := by
        rw [Finset.mul_sum]
      _ ≤ m * z2 := mul_le_mul_of_nonneg_left hZ hm
  exact div_le_div_of_nonneg_right hWeighted (by norm_num)

end QatlibDev.OpenQuestions.MUB6
