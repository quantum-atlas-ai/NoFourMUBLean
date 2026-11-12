import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedOperatorBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionOperatorBound
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6

namespace Qatlib.Tests.MUB6OperatorBoundsRegression

example : ∀ (a : ℂ) (s : Fin 9 → ℝ) (Rs : ℝ),
    Complex.normSq a = 1 → 0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 →
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    ‖seedBlockE a'‖ ≤ min 2 (‖seedBlockE a‖ + Rs) := @seed_phase_operator_bound

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    ‖completionBlockD H‖ ≤ Real.sqrt 6 := @completion_block_operator_bound

/-- The zero-radius consumer uses the actual phase theorem. -/
example : ‖seedBlockE 1‖ ≤ 2 := by
  have h := seed_phase_operator_bound 1 (fun _ => 0) 0 (by norm_num)
    (by norm_num) (by simp)
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    h.trans (min_le_left _ _)

private theorem minus_one_seed_norm : ‖seedBlockE (-1)‖ = Real.sqrt 2 := by
  have hGram : (seedBlockE (-1))ᴴ * seedBlockE (-1) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seedBlockE, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hSq : ‖seedBlockE (-1)‖ ^ 2 = 2 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hGram]
    simp [norm_smul]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (hSq.trans (Real.sq_sqrt (by norm_num)).symm)

/-- Every one of the nine phases is negative and nonzero; the matrix actually changes. -/
example : ‖seedBlockE (-1)‖ ≤ min 2 (‖seedBlockE 1‖ + 3 * Real.pi) ∧
    ‖seedBlockE (-1)‖ = Real.sqrt 2 := by
  have hEnergy : (∑ _k : Fin 9, (-Real.pi) ^ 2) ≤ (3 * Real.pi) ^ 2 := by
    norm_num
    nlinarith [sq_nonneg Real.pi]
  have hPhase : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm,
      Complex.exp_pi_mul_I]
    norm_num
  have h := seed_phase_operator_bound 1 (fun _ => -Real.pi) (3 * Real.pi)
    (by norm_num) (by positivity) hEnergy
  exact ⟨by simpa only [one_mul, hPhase] using h, minus_one_seed_norm⟩

/-- An actual small nonzero phase consumes the radius branch, which is strictly below two. -/
example :
    ‖seedBlockE ((-1 : ℂ) * Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ)))‖ ≤
      Real.sqrt 2 + 1 / 4 ∧ Real.sqrt 2 + 1 / 4 < 2 := by
  let s : Fin 9 → ℝ := fun k => if k = 0 then 1 / 4 else 0
  have hEnergy : (∑ k, s k ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := by
    norm_num [s, Fin.sum_univ_succ]
  have h := seed_phase_operator_bound (-1) s (1 / 4)
    (by norm_num) (by norm_num) hEnergy
  refine ⟨?_, ?_⟩
  · simpa only [s, ite_eq_left rfl, minus_one_seed_norm] using h.trans (min_le_right _ _)
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Large full turns preserve the center while spending all nine energies. -/
example : ‖seedBlockE 1‖ ≤ 2 := by
  have hEnergy : (∑ _k : Fin 9, (2 * Real.pi) ^ 2) ≤ (6 * Real.pi) ^ 2 := by
    norm_num
    nlinarith [sq_nonneg Real.pi]
  have hTurn : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have h := seed_phase_operator_bound 1 (fun _ => 2 * Real.pi) (6 * Real.pi)
    (by norm_num) (by positivity) hEnergy
  simpa only [hTurn, one_mul] using h.trans (min_le_left _ _)

private noncomputable def scaledIdentity : Matrix (Fin 6) (Fin 6) ℂ :=
  (Real.sqrt 6 : ℝ) • 1

private theorem scaledIdentity_grams :
    scaledIdentityᴴ * scaledIdentity = (6 : ℝ) • 1 ∧
    scaledIdentity * scaledIdentityᴴ = (6 : ℝ) • 1 := by
  simp [scaledIdentity, Matrix.conjTranspose_smul, smul_smul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- The actual D block of a whole scaled unitary attains the bound. -/
example : ‖completionBlockD scaledIdentity‖ ≤ Real.sqrt 6 ∧
    ‖completionBlockD scaledIdentity‖ = Real.sqrt 6 := by
  refine ⟨completion_block_operator_bound scaledIdentity scaledIdentity_grams.1
    scaledIdentity_grams.2, ?_⟩
  have hD : completionBlockD scaledIdentity =
      (Real.sqrt 6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp [completionBlockD, scaledIdentity, Matrix.one_apply, Fin.ext_iff, Fin.val_natAdd]
  rw [hD]
  simp [norm_smul, Real.sqrt_nonneg]

private def phaseSwapU : Matrix (Fin 6) (Fin 6) ℂ :=
  Complex.I • (Equiv.swap (0 : Fin 6) 2).permMatrix ℂ

private noncomputable def phaseSwapH : Matrix (Fin 6) (Fin 6) ℂ :=
  (Real.sqrt 6 : ℝ) • phaseSwapU

private theorem phaseSwap_grams :
    phaseSwapHᴴ * phaseSwapH = (6 : ℝ) • 1 ∧
    phaseSwapH * phaseSwapHᴴ = (6 : ℝ) • 1 := by
  have hU : Complex.I • (Equiv.swap (0 : Fin 6) 2).permMatrix ℂ ∈
      Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_permMatrix,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Matrix.permMatrix_mul]
    simp
  have hL : phaseSwapUᴴ * phaseSwapU = 1 := by
    simpa only [phaseSwapU, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hU
  have hR : phaseSwapU * phaseSwapUᴴ = 1 := by
    simpa only [phaseSwapU, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hU
  constructor
  all_goals
    simp only [phaseSwapH, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (6 : ℝ) • M) hL
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (6 : ℝ) • M) hR


/-- Nonreal phase and a swap across the actual 2+4 split retain a nonzero D entry. -/
example : ‖completionBlockD phaseSwapH‖ ≤ Real.sqrt 6 ∧
    completionBlockD phaseSwapH 1 1 = (Real.sqrt 6 : ℂ) * Complex.I := by
  refine ⟨completion_block_operator_bound phaseSwapH phaseSwap_grams.1
    phaseSwap_grams.2, ?_⟩
  change phaseSwapH 3 3 = (Real.sqrt 6 : ℂ) * Complex.I
  have hSwap : (Equiv.swap (0 : Fin 6) 2) (3 : Fin 6) = 3 := by decide
  norm_num [phaseSwapH, phaseSwapU, Equiv.Perm.permMatrix,
    PEquiv.toMatrix, Equiv.toPEquiv, hSwap]

#print axioms QatlibDev.OpenQuestions.MUB6.seed_phase_operator_bound
#print axioms QatlibDev.OpenQuestions.MUB6.completion_block_operator_bound

end Qatlib.Tests.MUB6OperatorBoundsRegression
