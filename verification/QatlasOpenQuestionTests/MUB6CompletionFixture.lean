/- Exact finite Hadamard and seed/frame inputs used only by regression consumers.
This elementary Fourier-table fixture carries no registered-paper coverage claim. -/

import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionDeficit
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockDisplacement
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockGrams
import QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.AncillaErrorLaws.AncillaErrorLaws
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithm.Tests.MUB6CompletionFixture

open QuantumAlgorithm.OpenQuestions.MUB6

private theorem cons_val_five {α : Type} {n : ℕ} (x : α) (u : Fin (n + 5) → α) :
    Matrix.vecCons x u (5 : Fin (n + 6)) = u (4 : Fin (n + 5)) := rfl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  cons_val_five

private theorem finite_index_probe (a b c d e f : ℂ) :
    (![a, b, c, d, e, f] : Fin 6 → ℂ) 2 = c ∧
    (![a, b, c, d, e, f] : Fin 6 → ℂ) 3 = d ∧
    (![a, b, c, d, e, f] : Fin 6 → ℂ) 5 = f := by
  simp

noncomputable def omega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
noncomputable def omegaBar : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
noncomputable def phi : ℂ := (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2

noncomputable def H : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 1, 1, 1, 1, 1;
     1, -1, 1, 1, -1, -1;
     1, 1, omega, omegaBar, omega, omegaBar;
     1, 1, omegaBar, omega, omegaBar, omega;
     1, -1, omega, omegaBar, -omega, -omegaBar;
     1, -1, omegaBar, omega, -omegaBar, -omega]

noncomputable def b : Fin 4 → ℂ := ![phi, 1, -1, -1]
def c : Fin 4 → ℂ := ![1, 1, -1, -1]
noncomputable def s (k : Fin 9) : ℝ := if k = 1 then Real.pi / 3 else 0
noncomputable def Rs : ℝ := Real.pi / 3

noncomputable def rawKB : Matrix (Fin 4) (Fin 2) ℂ :=
  !![4, 0; -2 * (phi + 1), 0; phi - 1, 1; phi - 1, -1]
def rawKC : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; -1, 0; 0, 1; 0, -1]
noncomputable def normalizerB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt 30)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ)]
noncomputable def normalizerC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
noncomputable def KB : Matrix (Fin 4) (Fin 2) ℂ := rawKB * normalizerB
noncomputable def KC : Matrix (Fin 4) (Fin 2) ℂ := rawKC * normalizerC
def C0 : Matrix (Fin 4) (Fin 2) ℂ := seedBlockC c
noncomputable def GC : Matrix (Fin 4) (Fin 2) ℂ := (1 / 4 : ℝ) • C0
noncomputable def J : Matrix (Fin 4) (Fin 2) ℂ := (1 / 2 : ℝ) • C0

theorem sqrt3_sq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt2_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrt30_sq : (Real.sqrt (30 : ℝ)) ^ 2 = 30 := Real.sq_sqrt (by norm_num)
theorem inv_sqrt2_sq : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num
theorem inv_sqrt30_sq : ((Real.sqrt (30 : ℝ))⁻¹) ^ 2 = 1 / 30 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem phi_normSq : Complex.normSq phi = 1 := by
  norm_num [phi, Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.I_re, Complex.I_im]

theorem center_a_normSq : Complex.normSq (-1 : ℂ) = 1 := by norm_num
theorem center_b_normSq (j : Fin 4) : Complex.normSq (b j) = 1 := by
  fin_cases j <;> norm_num [b, phi_normSq]
theorem center_c_normSq (j : Fin 4) : Complex.normSq (c j) = 1 := by
  fin_cases j <;> norm_num [c]

private theorem H_column_row0 (j : Fin 6) :
    (Hᴴ * H) 0 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 0 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_column_row1 (j : Fin 6) :
    (Hᴴ * H) 1 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 1 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_column_row2 (j : Fin 6) :
    (Hᴴ * H) 2 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 2 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_column_row3 (j : Fin 6) :
    (Hᴴ * H) 3 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 3 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_column_row4 (j : Fin 6) :
    (Hᴴ * H) 4 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 4 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_column_row5 (j : Fin 6) :
    (Hᴴ * H) 5 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 5 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem H_column_gram : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  fin_cases i
  · exact H_column_row0 j
  · exact H_column_row1 j
  · exact H_column_row2 j
  · exact H_column_row3 j
  · exact H_column_row4 j
  · exact H_column_row5 j

private theorem H_row_row0 (j : Fin 6) :
    (H * Hᴴ) 0 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 0 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_row_row1 (j : Fin 6) :
    (H * Hᴴ) 1 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 1 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_row_row2 (j : Fin 6) :
    (H * Hᴴ) 2 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 2 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_row_row3 (j : Fin 6) :
    (H * Hᴴ) 3 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 3 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_row_row4 (j : Fin 6) :
    (H * Hᴴ) 4 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 4 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

private theorem H_row_row5 (j : Fin 6) :
    (H * Hᴴ) 5 j = ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) 5 j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [H, omega, omegaBar, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem H_row_gram : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  fin_cases i
  · exact H_row_row0 j
  · exact H_row_row1 j
  · exact H_row_row2 j
  · exact H_row_row3 j
  · exact H_row_row4 j
  · exact H_row_row5 j

theorem omega_normSq : Complex.normSq omega = 1 := by
  norm_num [omega, Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.I_re, Complex.I_im]

theorem omegaBar_normSq : Complex.normSq omegaBar = 1 := by
  norm_num [omegaBar, Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.I_re, Complex.I_im]

theorem H_entry_normSq (i j : Fin 6) : Complex.normSq (H i j) = 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [H, omega_normSq, omegaBar_normSq]

theorem H_first_row (j : Fin 6) : H 0 j = 1 := by
  fin_cases j <;> rfl

theorem H_first_column (i : Fin 6) : H i 0 = 1 := by
  fin_cases i <;> rfl

theorem rawKB_gram :
    rawKBᴴ * rawKB = Matrix.diagonal ![(30 : ℂ), 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rawKB, phi, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.ext_iff, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem rawKC_gram :
    rawKCᴴ * rawKC = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rawKC, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff]

private theorem real_diagonal_normalization (d w : ℝ) (h : w ^ 2 * d = 1) :
    (starRingEnd ℂ) (w : ℂ) * (d : ℂ) * (w : ℂ) = 1 := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have he : w * d * w = 1 := by nlinarith [h]
  exact_mod_cast he

theorem KB_gram : KBᴴ * KB = 1 := by
  have hAssoc : KBᴴ * KB = normalizerBᴴ * (rawKBᴴ * rawKB) * normalizerB := by
    simp only [KB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc, rawKB_gram, normalizerB, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simpa only [Pi.star_apply, Complex.star_def, Matrix.cons_val_zero] using
      real_diagonal_normalization 30 ((Real.sqrt 30)⁻¹) (by
        rw [inv_sqrt30_sq]
        norm_num)
  · simpa only [Pi.star_apply, Complex.star_def, Matrix.cons_val_one,
      Matrix.cons_val_zero] using
      real_diagonal_normalization 2 ((Real.sqrt 2)⁻¹) (by
        rw [inv_sqrt2_sq]
        norm_num)

private theorem real_diagonal_const (w : ℝ) :
    Matrix.diagonal (fun _ : Fin 2 => (w : ℂ)) =
      w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  by_cases hij : i = j
  · simp [hij, Complex.real_smul]
  · simp [hij]

theorem KC_scaled : KC = ((Real.sqrt 2)⁻¹ : ℝ) • rawKC := by
  rw [KC, normalizerC, real_diagonal_const, Matrix.mul_smul, Matrix.mul_one]

theorem KC_gram : KCᴴ * KC = 1 := by
  rw [KC_scaled]
  have hRaw : rawKCᴴ * rawKC = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    rawKC_gram
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hRaw]
  have hScalar : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) = 1 := by
    nlinarith [inv_sqrt2_sq]
  rw [hScalar, one_smul]

theorem rawKB_kernel : seedBlockB b * rawKB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seedBlockB, b, rawKB, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem KB_kernel : seedBlockB b * KB = 0 := by
  rw [KB, ← Matrix.mul_assoc, rawKB_kernel, Matrix.zero_mul]

theorem rawKC_kernel : seedBlockB c * rawKC = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockB, c, rawKC, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff]

theorem KC_kernel : seedBlockB c * KC = 0 := by
  rw [KC, ← Matrix.mul_assoc, rawKC_kernel, Matrix.zero_mul]

theorem C0_gram : C0ᴴ * C0 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C0, seedBlockC, c, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.ext_iff]

theorem J_gram : Jᴴ * J = 1 := by
  simp only [J, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, C0_gram]
  norm_num

theorem GC_operator_bound : ‖GC‖ ≤ 1 / (2 : ℝ) := by
  have hJ : ‖J‖ ≤ 1 := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le J_gram
  have hGC : GC = (1 / 2 : ℝ) • J := by
    simp only [GC, J, smul_smul]
    norm_num
  rw [hGC, norm_smul]
  norm_num
  linarith

theorem KC_projection_scaled : KC * KCᴴ =
    (1 / 2 : ℝ) • (rawKC * rawKCᴴ) := by
  rw [KC_scaled]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [← pow_two, inv_sqrt2_sq]

theorem GC_projection :
    GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ := by
  rw [KC_projection_scaled]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GC, C0, seedBlockC, c, rawKC, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
      Complex.real_smul]

theorem phase_phi : phi * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) = 1 := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;>
    norm_num [phi, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [sqrt3_sq]

theorem radius_nonneg : 0 ≤ Rs := div_nonneg Real.pi_pos.le (by norm_num)
theorem energy_eq : (∑ k : Fin 9, s k ^ 2) = Rs ^ 2 := by
  simp [s, Rs, ite_pow]
theorem energy_bound : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2 := energy_eq.le
theorem inverse_parameter_pos : (0 : ℝ) < 2 := by norm_num

theorem phased_a : (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) = -1 := by
  simp [s]
theorem phased_b :
    (fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = c := by
  funext j
  fin_cases j
  · simpa [b, c, s] using phase_phi
  · simp [b, c, s]
  · simp [b, c, s]
  · simp [b, c, s]
theorem phased_c :
    (fun j : Fin 4 => c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = c := by
  funext j
  fin_cases j <;> simp [c, s]

theorem E_block : completionBlockE H = seedBlockE (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem B_block : completionBlockB H = seedBlockB c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem C_block : completionBlockC H = seedBlockC c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem E_phase_match :
    completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))) := by
  rw [phased_a]
  exact E_block
theorem B_phase_match :
    completionBlockB H = seedBlockB (fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) := by
  rw [phased_b]
  exact B_block
theorem C_phase_match :
    completionBlockC H = seedBlockC (fun j : Fin 4 => c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) := by
  rw [phased_c]
  exact C_block

theorem zero_energy : (∑ k : Fin 9, (0 : Fin 9 → ℝ) k ^ 2) ≤ (0 : ℝ) ^ 2 := by
  simp
theorem E_zero_match :
    completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * ((0 : Fin 9 → ℝ) 0 : ℂ))) := by
  simpa using E_block
theorem B_zero_match :
    completionBlockB H = seedBlockB (fun j : Fin 4 => c j * Complex.exp
      (Complex.I * ((0 : Fin 9 → ℝ) (Fin.castAdd 4 j).succ : ℂ))) := by
  simpa using B_block
theorem C_zero_match :
    completionBlockC H = seedBlockC (fun j : Fin 4 => c j * Complex.exp
      (Complex.I * ((0 : Fin 9 → ℝ) (Fin.natAdd 4 j).succ : ℂ))) := by
  simpa using C_block

theorem one_minus_phi_normSq : Complex.normSq (1 - phi) = 1 := by
  norm_num [phi, Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.I_re, Complex.I_im]
  nlinarith [sqrt3_sq]

/-- This is the actual B block, whose first variable entry is 1,
rather than the fixed center's first variable entry phi. -/
theorem actual_B_raw_frame :
    completionBlockB H * rawKB = !![0, 0; 4 * (1 - phi), 0] := by
  rw [B_block]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seedBlockB, c, rawKB, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem actual_B_frame :
    completionBlockB H * KB =
      !![0, 0; 4 * (1 - phi) * (((Real.sqrt 30)⁻¹ : ℝ) : ℂ), 0] := by
  rw [KB, ← Matrix.mul_assoc, actual_B_raw_frame]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizerB, Matrix.mul_diagonal]

theorem actual_B_frame_frobenius_sq :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB H * KB) ^ 2 =
      (8 / 15 : ℝ) := by
  have hNormal : Complex.normSq (((Real.sqrt 30)⁻¹ : ℝ) : ℂ) = 1 / 30 := by
    rw [Complex.normSq_ofReal, ← pow_two, inv_sqrt30_sq]
  have hEntry : Complex.normSq
      ((4 : ℂ) * (1 - phi) * (((Real.sqrt 30)⁻¹ : ℝ) : ℂ)) = 8 / 15 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, one_minus_phi_normSq, hNormal]
    norm_num
  rw [actual_B_frame, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  simp only [Fin.sum_univ_two]
  change Complex.normSq (0 : ℂ) + Complex.normSq (0 : ℂ) +
    (Complex.normSq ((4 : ℂ) * (1 - phi) * (((Real.sqrt 30)⁻¹ : ℝ) : ℂ)) +
      Complex.normSq (0 : ℂ)) = (8 / 15 : ℝ)
  rw [hEntry]
  norm_num

/-- The actual nonzero seed-matched fixture has strictly positive deficit.
This uses the independently computed first compressed error and G15,
without calling the phase trace bound under regression. -/
theorem actual_deficit_trace_positive :
    let Y := KCᴴ * completionBlockD H * KB
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re > 0 := by
  let D : Matrix (Fin 4) (Fin 4) ℂ := completionBlockD H
  let P : Matrix (Fin 4) (Fin 4) ℂ := 1 - KC * KCᴴ
  let Y : Matrix (Fin 2) (Fin 2) ℂ := KCᴴ * D * KB
  change ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re > 0
  have hBlocks : (completionBlockB H)ᴴ * completionBlockB H + Dᴴ * D =
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    (completion_actual_block_grams H H_column_gram H_row_gram).2.1
  have hTrace :
      ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB H * KB) ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2 :=
    (completion_deficit_gram (completionBlockB H) D KB KC KB_gram KC_gram hBlocks).2.2
  rw [hTrace, actual_B_frame_frobenius_sq]
  have hOther : 0 ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2 :=
    sq_nonneg _
  linarith

end QuantumAlgorithm.Tests.MUB6CompletionFixture
