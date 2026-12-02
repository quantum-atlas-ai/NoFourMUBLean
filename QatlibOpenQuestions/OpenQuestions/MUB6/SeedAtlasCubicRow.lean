module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Real and imaginary rows of the third derivative of a quadratic phase
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.CubicRow

/-- The source orders the real Gram rows before the imaginary rows. -/
def component (imaginary : Bool) (z : ℂ) : ℝ := if imaginary then z.im else z.re

/-- Extract the selected Gram component of the third jet after summing all columns.
The quadratic phase has initial velocity u and acceleration h. -/
theorem sum_components {ι : Type*} [Fintype ι] (b : Bool) (z : ι → ℂ) (u h : ι → ℝ) :
    component b (-((3 : ℝ) • (∑ k, z k * ((u k * h k : ℝ) : ℂ))) -
      (∑ k, Complex.I * z k * (u k : ℂ) * ((u k * u k : ℝ) : ℂ))) =
    ∑ k, (3 * (if b then -(z k).im else -(z k).re) * h k * u k +
      (if b then -(z k).re else (z k).im) * (u k)^3) := by
  rw [Complex.real_smul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  cases b <;> simp only [component, ite_true, Bool.false_eq_true, ite_false,
    Complex.re_sum, Complex.im_sum] <;> apply Finset.sum_congr rfl <;> intro k _
  all_goals
    simp [Complex.mul_re, Complex.mul_im]
    ring

end QatlibOpenQuestions.MUB6.SeedAtlas.CubicRow
