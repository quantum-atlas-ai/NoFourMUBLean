module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Soundness of the exact check of the atlas field `IsUnit Mth.det`. -/
public section

set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.AtlasFrames

structure Frame where
  denominator : ℕ
  numerator : Matrix (Fin 4) (Fin 4) ℤ

private def minor3 (a : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
    a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
    a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0

private def det4 (a : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ j : Fin 4, (-1) ^ (j : ℕ) * a 0 j * minor3 (a.submatrix Fin.succ j.succAbove)

private theorem det4_eq (a : Matrix (Fin 4) (Fin 4) ℤ) : det4 a = a.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [det4, minor3, Matrix.det_fin_three]

def Frame.check (f : Frame) : Bool :=
  decide (f.denominator ≠ 0) && decide (det4 f.numerator ≠ 0)

noncomputable def Frame.realMatrix (f : Frame) : Matrix (Fin 4) (Fin 4) ℝ :=
  (f.denominator : ℝ)⁻¹ • f.numerator.map (fun x => (x : ℝ))

theorem Frame.sound (f : Frame) (h : f.check = true) : IsUnit f.realMatrix.det := by
  obtain ⟨hd, hn⟩ : f.denominator ≠ 0 ∧ f.numerator.det ≠ 0 := by
    simpa [Frame.check, det4_eq] using h
  have den : (f.denominator : ℝ) ≠ 0 := by exact_mod_cast hd
  have num : (f.numerator.det : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [isUnit_iff_ne_zero, Frame.realMatrix, Matrix.det_smul, ← Int.cast_det]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero den)) num

end QatlibOpenQuestions.MUB6.AtlasFrames
