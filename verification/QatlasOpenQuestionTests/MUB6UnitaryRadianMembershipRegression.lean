import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianMembership
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellTaylorCover
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6UnitaryRadianMembershipRegression

/-- 1. Full frozen main type, bound to the actual theorem. -/
example : ∀ A T B G : ℝ,
    unitaryRadianMatrix A T B G ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  @unitary_radian_matrix_mem_unitary

private theorem radianPhase_re (r : ℝ) : (radianPhase r).re = Real.cos r := by
  unfold radianPhase
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem radianPhase_im (r : ℝ) : (radianPhase r).im = Real.sin r := by
  unfold radianPhase
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

private theorem im_mul_real (z : ℂ) (t : ℝ) :
    Complex.im (z * (t : ℂ)) = z.im * t := by
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

private theorem im_phase_cos (r T : ℝ) :
    Complex.im (radianPhase r * (Real.cos T : ℂ)) = Real.sin r * Real.cos T := by
  rw [im_mul_real, radianPhase_im]

private theorem im_phase_sin (r T : ℝ) :
    Complex.im (radianPhase r * (Real.sin T : ℂ)) = Real.sin r * Real.sin T := by
  rw [im_mul_real, radianPhase_im]

private theorem im_neg_phase_sin (r T : ℝ) :
    Complex.im (-radianPhase r * (Real.sin T : ℂ)) = -(Real.sin r * Real.sin T) := by
  rw [neg_mul, Complex.neg_im, im_mul_real, radianPhase_im]

private theorem sin_three_pos : 0 < Real.sin 3 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem sin_three_tenths_pos : 0 < Real.sin 0.3 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem sin_seven_tenths_pos : 0 < Real.sin 1.7 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private theorem cos_three_tenths_pos : 0 < Real.cos 0.3 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

/-- 2. Zero angles: the actual matrix is `I`, and membership holds. -/
example :
    unitaryRadianMatrix 0 0 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      unitaryRadianMatrix 0 0 0 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitaryRadianMatrix, radianPhase]
  · exact unitary_radian_matrix_mem_unitary 0 0 0 0

/-- 3. `T = Real.pi / 2` endpoint: diagonal entries vanish and off-diagonal
entries stay nonzero; membership holds without dividing by `sin`/`cos`. -/
example :
    unitaryRadianMatrix 0 (Real.pi / 2) 0 0 = !![0, 1; -1, 0] ∧
      unitaryRadianMatrix 0 (Real.pi / 2) 0 0 0 0 = 0 ∧
      unitaryRadianMatrix 0 (Real.pi / 2) 0 0 1 1 = 0 ∧
      unitaryRadianMatrix 0 (Real.pi / 2) 0 0 0 1 ≠ 0 ∧
      unitaryRadianMatrix 0 (Real.pi / 2) 0 0 1 0 ≠ 0 ∧
      unitaryRadianMatrix 0 (Real.pi / 2) 0 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitaryRadianMatrix, radianPhase, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · simp [unitaryRadianMatrix, radianPhase, Real.cos_pi_div_two]
  · simp [unitaryRadianMatrix, radianPhase, Real.cos_pi_div_two]
  · simp [unitaryRadianMatrix, radianPhase, Real.sin_pi_div_two]
  · simp [unitaryRadianMatrix, radianPhase, Real.sin_pi_div_two]
  · exact unitary_radian_matrix_mem_unitary 0 (Real.pi / 2) 0 0

/-- 4. Nonreal phases: for `A = 1`, `T = 0.3`, `B = 2`, `G = -0.7` all four
actual entries have nonzero imaginary part, and membership still holds. -/
example :
    let U := unitaryRadianMatrix 1 0.3 2 (-0.7)
    Complex.im (U 0 0) ≠ 0 ∧ Complex.im (U 0 1) ≠ 0 ∧
      Complex.im (U 1 0) ≠ 0 ∧ Complex.im (U 1 1) ≠ 0 ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h00 : Complex.im (unitaryRadianMatrix 1 0.3 2 (-0.7) 0 0) ≠ 0 := by
    show Complex.im (radianPhase (1 + 2) * (Real.cos 0.3 : ℂ)) ≠ 0
    rw [im_phase_cos, show (1:ℝ) + 2 = 3 by norm_num]
    exact mul_ne_zero (Ne.symm (ne_of_lt sin_three_pos))
      (Ne.symm (ne_of_lt cos_three_tenths_pos))
  have h01 : Complex.im (unitaryRadianMatrix 1 0.3 2 (-0.7) 0 1) ≠ 0 := by
    show Complex.im (radianPhase (1 + -0.7) * (Real.sin 0.3 : ℂ)) ≠ 0
    rw [im_phase_sin, show (1:ℝ) + -0.7 = 0.3 by norm_num]
    exact mul_ne_zero (Ne.symm (ne_of_lt sin_three_tenths_pos))
      (Ne.symm (ne_of_lt sin_three_tenths_pos))
  have h10 : Complex.im (unitaryRadianMatrix 1 0.3 2 (-0.7) 1 0) ≠ 0 := by
    show Complex.im (-radianPhase (1 - -0.7) * (Real.sin 0.3 : ℂ)) ≠ 0
    rw [im_neg_phase_sin, show (1:ℝ) - -0.7 = 1.7 by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero (Ne.symm (ne_of_lt sin_seven_tenths_pos))
      (Ne.symm (ne_of_lt sin_three_tenths_pos)))
  have h11 : Complex.im (unitaryRadianMatrix 1 0.3 2 (-0.7) 1 1) ≠ 0 := by
    show Complex.im (radianPhase (1 - 2) * (Real.cos 0.3 : ℂ)) ≠ 0
    rw [im_phase_cos, show (1:ℝ) - 2 = -1 by norm_num, Real.sin_neg, neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (Ne.symm (ne_of_lt sin_one_pos))
      (Ne.symm (ne_of_lt cos_three_tenths_pos)))
  exact ⟨h00, h01, h10, h11, unitary_radian_matrix_mem_unitary 1 0.3 2 (-0.7)⟩

/-- 5. Actual midpoint angles of the genuine `unitary_uniform_cell_taylor_cover`
indices (the G32/G53 generated `ja/jt/jb/jc`) give unitary membership. -/
example : ∀ (N : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ),
    0 < N → 4 ∣ N → V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
    ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
      let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
      let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
      let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
      let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
      unitaryRadianMatrix A T B G ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro N V hN hfour hV
  obtain ⟨ja, jt, jb, jc, _x, _y, _z, _w, _hb, _hrest⟩ :=
    unitary_uniform_cell_taylor_cover N V hN hfour hV
  exact ⟨ja, jt, jb, jc, unitary_radian_matrix_mem_unitary _ _ _ _⟩

/-- Concrete instance of the cover midpoints at `N = 8` on the identity. -/
example : ∃ ja : Fin (8 / 2), ∃ jt : Fin (8 / 4), ∃ jb jc : Fin 8,
    let A := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (8 : ℝ))
    let T := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (8 : ℝ))
    let B := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (8 : ℝ))
    let G := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (8 : ℝ))
    unitaryRadianMatrix A T B G ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp
  obtain ⟨ja, jt, jb, jc, _x, _y, _z, _w, _hb, _hrest⟩ :=
    unitary_uniform_cell_taylor_cover 8 1 (by norm_num) (by decide) hV
  exact ⟨ja, jt, jb, jc, unitary_radian_matrix_mem_unitary _ _ _ _⟩

/-- 6. Both Gram directions from the actual membership. -/
example : ∀ A T B G : ℝ,
    star (unitaryRadianMatrix A T B G) * unitaryRadianMatrix A T B G =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      unitaryRadianMatrix A T B G * star (unitaryRadianMatrix A T B G) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro A T B G
  have h := unitary_radian_matrix_mem_unitary A T B G
  exact ⟨h.1, h.2⟩

-- 7. Axiom closure of the frozen main theorem is audited by the verifier
-- through the `@`-binding above; `#print axioms` records it explicitly.
#print axioms unitary_radian_matrix_mem_unitary

end QuantumAlgorithm.Tests.MUB6UnitaryRadianMembershipRegression
