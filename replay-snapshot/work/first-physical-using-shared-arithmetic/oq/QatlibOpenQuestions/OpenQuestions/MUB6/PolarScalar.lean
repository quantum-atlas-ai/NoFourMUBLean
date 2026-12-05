module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- Rationalization and a uniform upper bound for the singular-value gap
in the Stage A polar comparison. Both denominators remain strictly positive. -/
theorem polar_sqrt_gap {a ell q : ℝ}
    (ha : 0 < a) (hell : 0 ≤ ell) (hellq : ell ≤ q) (hqa : q < a) :
    0 < Real.sqrt a + Real.sqrt (a - ell) ∧
    0 < Real.sqrt a + Real.sqrt (a - q) ∧
    Real.sqrt a - Real.sqrt (a - ell) =
      ell / (Real.sqrt a + Real.sqrt (a - ell)) ∧
    0 ≤ Real.sqrt a - Real.sqrt (a - ell) ∧
    Real.sqrt a - Real.sqrt (a - ell) ≤
      ell / (Real.sqrt a + Real.sqrt (a - q)) := by
  have haell : 0 ≤ a - ell := by linarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hdenell : 0 < Real.sqrt a + Real.sqrt (a - ell) :=
    add_pos_of_pos_of_nonneg hsqa (Real.sqrt_nonneg _)
  have hdenq : 0 < Real.sqrt a + Real.sqrt (a - q) :=
    add_pos_of_pos_of_nonneg hsqa (Real.sqrt_nonneg _)
  have hid : Real.sqrt a - Real.sqrt (a - ell) =
      ell / (Real.sqrt a + Real.sqrt (a - ell)) := by
    apply (eq_div_iff (ne_of_gt hdenell)).2
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt haell]
  have hnonneg : 0 ≤ Real.sqrt a - Real.sqrt (a - ell) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_self a hell))
  have hdenle : Real.sqrt a + Real.sqrt (a - q) ≤
      Real.sqrt a + Real.sqrt (a - ell) :=
    add_le_add_right (Real.sqrt_le_sqrt (sub_le_sub_left hellq a)) _
  refine ⟨hdenell, hdenq, hid, hnonneg, ?_⟩
  rw [hid]
  exact div_le_div_of_nonneg_left hell hdenq hdenle

/-- The two nonnegative deficit eigenvalues control the squared Frobenius
error of the Stage A polar comparator through their trace bound. -/
theorem polar_two_deficit_square_bound {a ell0 ell1 q : ℝ}
    (ha : 0 < a) (hell0 : 0 ≤ ell0) (hell1 : 0 ≤ ell1)
    (hsum : ell0 + ell1 ≤ q) (hqa : q < a) :
    0 < Real.sqrt a + Real.sqrt (a - q) ∧
    (Real.sqrt a - Real.sqrt (a - ell0)) ^ 2 +
      (Real.sqrt a - Real.sqrt (a - ell1)) ^ 2 ≤
      (q / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 := by
  have hell0q : ell0 ≤ q := by linarith
  have hell1q : ell1 ≤ q := by linarith
  have hq : 0 ≤ q := by linarith
  rcases polar_sqrt_gap ha hell0 hell0q hqa with
    ⟨_, hden, _, hnonneg0, hbound0⟩
  rcases polar_sqrt_gap ha hell1 hell1q hqa with
    ⟨_, _, _, hnonneg1, hbound1⟩
  have hquot0 : 0 ≤ ell0 / (Real.sqrt a + Real.sqrt (a - q)) :=
    div_nonneg hell0 hden.le
  have hquot1 : 0 ≤ ell1 / (Real.sqrt a + Real.sqrt (a - q)) :=
    div_nonneg hell1 hden.le
  have hsq0 : (Real.sqrt a - Real.sqrt (a - ell0)) ^ 2 ≤
      (ell0 / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hbound0)
      (add_nonneg hquot0 hnonneg0)
    nlinarith
  have hsq1 : (Real.sqrt a - Real.sqrt (a - ell1)) ^ 2 ≤
      (ell1 / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hbound1)
      (add_nonneg hquot1 hnonneg1)
    nlinarith
  have hdeficit : ell0 ^ 2 + ell1 ^ 2 ≤ q ^ 2 := by
    have hprod := mul_nonneg hell0 hell1
    have hsumprod := mul_nonneg (sub_nonneg.mpr hsum)
      (add_nonneg hq (add_nonneg hell0 hell1))
    nlinarith
  refine ⟨hden, ?_⟩
  calc
    _ ≤ (ell0 / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 +
        (ell1 / (Real.sqrt a + Real.sqrt (a - q))) ^ 2 :=
      add_le_add hsq0 hsq1
    _ = (ell0 ^ 2 + ell1 ^ 2) /
        (Real.sqrt a + Real.sqrt (a - q)) ^ 2 := by
      rw [div_pow, div_pow, add_div]
    _ ≤ q ^ 2 / (Real.sqrt a + Real.sqrt (a - q)) ^ 2 :=
      div_le_div_of_nonneg_right hdeficit (sq_nonneg _)
    _ = _ := (div_pow _ _ _).symm

end QatlibDev.OpenQuestions.MUB6
