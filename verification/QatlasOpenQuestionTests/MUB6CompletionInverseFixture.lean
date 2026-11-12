import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedColumnFrameInverseNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ColumnFrameKernelComplement
import QatlasOpenQuestionTests.MUB6CompletionPhaseRegression
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6
open Qatlib.Tests.MUB6CompletionFixture
namespace Qatlib.Tests.MUB6CompletionInverseFixture
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

noncomputable def pB (i : Fin 4) : ℂ := (starRingEnd ℂ) (b i)
noncomputable def SB : ℂ := ∑ i : Fin 4, pB i
noncomputable def MB : Matrix (Fin 4) (Fin 2) ℂ := fun i j => if j = 0 then 1 else pB i
noncomputable def dB : ℝ := 16 - ‖SB‖ ^ 2
noncomputable def GB : Matrix (Fin 4) (Fin 2) ℂ := fun i j =>
  if j = 0 then ((4 : ℂ) - pB i * (starRingEnd ℂ) SB) / (dB : ℂ)
  else ((4 : ℂ) * pB i - SB) / (dB : ℂ)

theorem pB_unit (i : Fin 4) : Complex.normSq (pB i) = 1 := by
  simpa only [pB, Complex.normSq_conj] using center_b_normSq i

theorem SB_eq_omega : SB = omega := by
  apply Complex.ext
  all_goals norm_num [SB, pB, b, phi, omega, Fin.sum_univ_four,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq]
  all_goals ring

theorem SB_norm : ‖SB‖ = 1 := by
  have hs : ‖SB‖ ^ 2 = 1 := by rw [Complex.sq_norm, SB_eq_omega, omega_normSq]
  nlinarith [norm_nonneg SB]

theorem SB_gap : ‖∑ i : Fin 4, pB i‖ < 4 := by
  change ‖SB‖ < 4
  rw [SB_norm]
  norm_num

theorem MB_eq_adjoint : MB = (seedBlockB b)ᴴ := by
  ext i j
  fin_cases j
  all_goals simp [MB, pB, seedBlockB, Matrix.conjTranspose_apply]

theorem GB_inverse : GB = MB * (MBᴴ * MB)⁻¹ :=
  (seed_column_frame_explicit_inverse pB pB_unit SB_gap).2.2.2.2.1

theorem GB_right_inverse : seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := (seed_column_frame_explicit_inverse pB pB_unit SB_gap).2.2.2.2.2.1
  change MBᴴ * GB = 1 at h
  simpa only [MB_eq_adjoint, Matrix.conjTranspose_conjTranspose] using h

/-- Reuse the actual accepted generic conditional bridge with the independently
certified phi-dependent KB; no new square-block proof is copied here. -/
theorem GB_projection : GB * seedBlockB b =
    (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ := by
  have hMG : MBᴴ * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa only [MB_eq_adjoint, Matrix.conjTranspose_conjTranspose] using GB_right_inverse
  have hMK : MBᴴ * KB = 0 := by
    simpa only [MB_eq_adjoint, Matrix.conjTranspose_conjTranspose] using KB_kernel
  have h := column_frame_kernel_complement_of_certificates MB GB KB
    GB_inverse hMG KB_gram hMK
  simpa only [MB_eq_adjoint, Matrix.conjTranspose_conjTranspose] using h

theorem GB_exact_norm : ‖GB‖ = 1 / Real.sqrt 3 := by
  have h := seed_column_frame_inverse_operator_norm pB pB_unit SB_gap
  change ‖GB‖ = 1 / Real.sqrt (4 - ‖SB‖) at h
  rw [SB_norm] at h
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num] at h
  exact h

theorem GB_operator_bound : ‖GB‖ ≤ 1 / (1 : ℝ) := by
  have hs : (1 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [sqrt3_sq, Real.sqrt_nonneg 3]
  rw [GB_exact_norm]
  exact one_div_le_one_div_of_le zero_lt_one hs

end Qatlib.Tests.MUB6CompletionInverseFixture
