import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseCellZBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryRadianMembership
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
set_option backward.isDefEq.respectTransparency false
/-! Explicit center/frame data for a real dephased, realizable seed.
No conclusion about the existence of four mutually unbiased bases is asserted. -/
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QatlibDev.OpenQuestions.MUB6.SignedSeed

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def signs : Fin 4 → ℂ := ![1, 1, -1, -1]
noncomputable def r : ℝ := Real.sqrt 2 / 2
noncomputable def K : Matrix (Fin 4) (Fin 2) ℂ :=
  !![(r : ℂ), 0; -(r : ℂ), 0; 0, (r : ℂ); 0, -(r : ℂ)]
noncomputable def G : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1/4, 1/4; 1/4, 1/4; 1/4, -1/4; 1/4, -1/4]
noncomputable def comparison (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -(seedBlockC signs * (seedBlockE (-1))ᴴ * Gᴴ) +
    (Real.sqrt 6 : ℝ) • (K * U * Kᴴ)

lemma r_sq : r ^ 2 = 1/2 := by
  dsimp [r]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
lemma rC_sq : (r : ℂ) ^ 2 = 1/2 := by
  rw [← Complex.ofReal_pow, r_sq]
  norm_num
lemma signs_unit (i : Fin 4) : Complex.normSq (signs i) = 1 := by
  fin_cases i <;> norm_num [signs]
lemma signs_sum : (∑ i, signs i) = 0 := by
  norm_num [signs, Fin.sum_univ_succ]
lemma K_gram : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, K,
      Fin.sum_univ_succ, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> nlinarith [r_sq]
lemma B_kernel : seedBlockB signs * K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockB, signs, K, Matrix.mul_apply, Fin.sum_univ_succ]
lemma C_star : (seedBlockC signs)ᴴ = seedBlockB signs := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockB, seedBlockC, signs, Matrix.conjTranspose_apply]
lemma B_inverse : seedBlockB signs * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockB, signs, G, Matrix.mul_apply, Fin.sum_univ_succ]
lemma range_projection : G * seedBlockB signs =
    (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, G, K, seedBlockB, signs,
      Fin.sum_univ_succ, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> nlinarith [r_sq]
lemma G_gram : Gᴴ * G = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, G, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
lemma G_norm : ‖G‖ = 1/2 := by
  have h : ‖G‖ ^ 2 = (1/4 : ℝ) := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, G_gram]
    norm_num [norm_smul]
  nlinarith [norm_nonneg G]

lemma comparison_02 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    comparison U 0 2 = -1/2 + (Real.sqrt 6 : ℂ)/2 * U 0 1 := by
  simp only [comparison, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [K, G, seedBlockC, seedBlockE, signs, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [r_sq] <;> ring
lemma comparison_03 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    comparison U 0 3 = -1/2 - (Real.sqrt 6 : ℂ)/2 * U 0 1 := by
  simp only [comparison, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [K, G, seedBlockC, seedBlockE, signs, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [r_sq] <;> ring

lemma comparison_00 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    comparison U 0 0 = -1/2 + (Real.sqrt 6 : ℂ)/2 * U 0 0 := by
  simp only [comparison, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [K, G, seedBlockC, seedBlockE, signs, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [r_sq] <;> ring
lemma comparison_01 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    comparison U 0 1 = -1/2 - (Real.sqrt 6 : ℂ)/2 * U 0 0 := by
  simp only [comparison, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [K, G, seedBlockC, seedBlockE, signs, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [r_sq] <;> ring

end QatlibDev.OpenQuestions.MUB6.SignedSeed
