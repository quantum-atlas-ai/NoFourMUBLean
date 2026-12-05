module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryRadianData
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

open scoped Matrix

private theorem radianPhase_zero : radianPhase 0 = 1 := by
  simp [radianPhase]

private theorem radianPhase_add (r s : ℝ) :
    radianPhase (r + s) = radianPhase r * radianPhase s := by
  unfold radianPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugation negates a real radian phase. -/
private theorem radianPhase_star (r : ℝ) :
    star (radianPhase r) = radianPhase (-r) := by
  unfold radianPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Actual phase overlap: `conj (radianPhase r) * radianPhase s = radianPhase (s - r)`. -/
private theorem radianPhase_star_mul (r s : ℝ) :
    star (radianPhase r) * radianPhase s = radianPhase (s - r) := by
  rw [radianPhase_star, ← radianPhase_add]
  congr 1
  ring

private theorem radianPhase_star_mul_of_sub_eq {r s t : ℝ} (h : s - r = t) :
    star (radianPhase r) * radianPhase s = radianPhase t := by
  rw [radianPhase_star_mul, h]

private theorem radianPhase_star_self (r : ℝ) :
    star (radianPhase r) * radianPhase r = 1 := by
  rw [radianPhase_star_mul, sub_self, radianPhase_zero]

private theorem ofReal_cos_sq_add_sin_sq (T : ℝ) :
    ((Real.cos T : ℂ)) ^ 2 + ((Real.sin T : ℂ)) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Real.cos_sq_add_sin_sq, Complex.ofReal_one]

private theorem unitaryRadianMatrix_apply_zero_zero (A T B G : ℝ) :
    unitaryRadianMatrix A T B G 0 0 = radianPhase (A + B) * (Real.cos T : ℂ) := rfl

private theorem unitaryRadianMatrix_apply_zero_one (A T B G : ℝ) :
    unitaryRadianMatrix A T B G 0 1 = radianPhase (A + G) * (Real.sin T : ℂ) := rfl

private theorem unitaryRadianMatrix_apply_one_zero (A T B G : ℝ) :
    unitaryRadianMatrix A T B G 1 0 = -radianPhase (A - G) * (Real.sin T : ℂ) := rfl

private theorem unitaryRadianMatrix_apply_one_one (A T B G : ℝ) :
    unitaryRadianMatrix A T B G 1 1 = radianPhase (A - B) * (Real.cos T : ℂ) := rfl

/-- Diagonal Gram entry at `(0,0)`: `|phase|^2 * cos^2 + |phase|^2 * sin^2`. -/
private theorem unitaryRadianMatrix_gram_zero_zero (A T B G : ℝ) :
    (star (unitaryRadianMatrix A T B G) * unitaryRadianMatrix A T B G) 0 0 = 1 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    unitaryRadianMatrix_apply_zero_zero, unitaryRadianMatrix_apply_one_zero]
  have e1 :
      star (radianPhase (A + B) * (Real.cos T : ℂ)) *
          (radianPhase (A + B) * (Real.cos T : ℂ)) =
        (star (radianPhase (A + B)) * radianPhase (A + B)) *
          ((Real.cos T : ℂ) * (Real.cos T : ℂ)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 :
      star (-radianPhase (A - G) * (Real.sin T : ℂ)) *
          (-radianPhase (A - G) * (Real.sin T : ℂ)) =
        (star (radianPhase (A - G)) * radianPhase (A - G)) *
          ((Real.sin T : ℂ) * (Real.sin T : ℂ)) := by
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1, e2, radianPhase_star_self, radianPhase_star_self, one_mul, one_mul]
  rw [← sq, ← sq, ofReal_cos_sq_add_sin_sq]

/-- Off-diagonal Gram entry at `(0,1)`: the two phase overlaps coincide. -/
private theorem unitaryRadianMatrix_gram_zero_one (A T B G : ℝ) :
    (star (unitaryRadianMatrix A T B G) * unitaryRadianMatrix A T B G) 0 1 = 0 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    unitaryRadianMatrix_apply_zero_zero, unitaryRadianMatrix_apply_one_one,
    unitaryRadianMatrix_apply_zero_one, unitaryRadianMatrix_apply_one_zero]
  have e1 :
      star (radianPhase (A + B) * (Real.cos T : ℂ)) *
          (radianPhase (A + G) * (Real.sin T : ℂ)) =
        (star (radianPhase (A + B)) * radianPhase (A + G)) *
          ((Real.cos T : ℂ) * (Real.sin T : ℂ)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 :
      star (-radianPhase (A - G) * (Real.sin T : ℂ)) *
          (radianPhase (A - B) * (Real.cos T : ℂ)) =
        -((star (radianPhase (A - G)) * radianPhase (A - B)) *
          ((Real.sin T : ℂ) * (Real.cos T : ℂ))) := by
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1, e2,
    radianPhase_star_mul_of_sub_eq (r := A + B) (s := A + G) (t := G - B) (by ring),
    radianPhase_star_mul_of_sub_eq (r := A - G) (s := A - B) (t := G - B) (by ring)]
  ring

/-- Off-diagonal Gram entry at `(1,0)`: the two phase overlaps coincide. -/
private theorem unitaryRadianMatrix_gram_one_zero (A T B G : ℝ) :
    (star (unitaryRadianMatrix A T B G) * unitaryRadianMatrix A T B G) 1 0 = 0 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    unitaryRadianMatrix_apply_zero_zero, unitaryRadianMatrix_apply_one_one,
    unitaryRadianMatrix_apply_zero_one, unitaryRadianMatrix_apply_one_zero]
  have e1 :
      star (radianPhase (A + G) * (Real.sin T : ℂ)) *
          (radianPhase (A + B) * (Real.cos T : ℂ)) =
        (star (radianPhase (A + G)) * radianPhase (A + B)) *
          ((Real.sin T : ℂ) * (Real.cos T : ℂ)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 :
      star (radianPhase (A - B) * (Real.cos T : ℂ)) *
          (-radianPhase (A - G) * (Real.sin T : ℂ)) =
        -((star (radianPhase (A - B)) * radianPhase (A - G)) *
          ((Real.cos T : ℂ) * (Real.sin T : ℂ))) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1, e2,
    radianPhase_star_mul_of_sub_eq (r := A + G) (s := A + B) (t := B - G) (by ring),
    radianPhase_star_mul_of_sub_eq (r := A - B) (s := A - G) (t := B - G) (by ring)]
  ring

/-- Diagonal Gram entry at `(1,1)`: `|phase|^2 * sin^2 + |phase|^2 * cos^2`. -/
private theorem unitaryRadianMatrix_gram_one_one (A T B G : ℝ) :
    (star (unitaryRadianMatrix A T B G) * unitaryRadianMatrix A T B G) 1 1 = 1 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    unitaryRadianMatrix_apply_zero_one, unitaryRadianMatrix_apply_one_one]
  have e1 :
      star (radianPhase (A + G) * (Real.sin T : ℂ)) *
          (radianPhase (A + G) * (Real.sin T : ℂ)) =
        (star (radianPhase (A + G)) * radianPhase (A + G)) *
          ((Real.sin T : ℂ) * (Real.sin T : ℂ)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 :
      star (radianPhase (A - B) * (Real.cos T : ℂ)) *
          (radianPhase (A - B) * (Real.cos T : ℂ)) =
        (star (radianPhase (A - B)) * radianPhase (A - B)) *
          ((Real.cos T : ℂ) * (Real.cos T : ℂ)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1, e2, radianPhase_star_self, radianPhase_star_self, one_mul, one_mul]
  rw [← sq, ← sq, add_comm, ofReal_cos_sq_add_sin_sq]

/-- All-angle U(2) membership of the actual radian parameter matrix. The two
diagonal entries reduce by `cos^2 + sin^2`, the two off-diagonal entries cancel
by the actual phase overlap, with no division by `sin`/`cos` and no range or
nonvanishing hypotheses on the four real angles. -/
theorem unitary_radian_matrix_mem_unitary :
    ∀ A T B G : ℝ, unitaryRadianMatrix A T B G ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro A T B G
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j
  · exact unitaryRadianMatrix_gram_zero_zero A T B G
  · exact unitaryRadianMatrix_gram_zero_one A T B G
  · exact unitaryRadianMatrix_gram_one_zero A T B G
  · exact unitaryRadianMatrix_gram_one_one A T B G

end QatlibDev.OpenQuestions.MUB6
