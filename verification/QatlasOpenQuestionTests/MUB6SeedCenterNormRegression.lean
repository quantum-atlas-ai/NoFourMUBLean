import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedCenterOperatorNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedOperatorBound
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6SeedCenterNormRegression

example : ∀ (a : ℂ), Complex.normSq a = 1 →
    ‖seedBlockE a‖ = Real.sqrt (2 + ‖(1 : ℂ) + a‖) := @seed_center_operator_norm

/-- The all-one center reaches the maximal operator norm. -/
example : ‖seedBlockE 1‖ = 2 := by
  have h := seed_center_operator_norm 1 (by norm_num)
  norm_num at h
  exact h.trans (show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])

/-- The zero Gram off-diagonal endpoint remains in the exact formula. -/
example : ‖seedBlockE (-1)‖ = Real.sqrt 2 := by
  simpa only [add_neg_cancel, norm_zero, add_zero] using
    seed_center_operator_norm (-1) (by norm_num)

/-- A genuinely nonreal center keeps the exact complex modulus. -/
example : ‖seedBlockE Complex.I‖ = Real.sqrt (2 + Real.sqrt 2) := by
  have hNorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
  simpa only [hNorm] using seed_center_operator_norm Complex.I (by norm_num)

/-- The proved closed center norm supplies the actual Astar in the phased block bound. -/
example (a : ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1) (hRs : 0 ≤ Rs)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2) :
    ‖seedBlockE (a * Complex.exp (Complex.I * (s 0 : ℂ)))‖ ≤
      min 2 (Real.sqrt (2 + ‖(1 : ℂ) + a‖) + Rs) := by
  rw [← seed_center_operator_norm a ha]
  exact seed_phase_operator_bound a s Rs ha hRs hEnergy

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_center_operator_norm

end QuantumAlgorithm.Tests.MUB6SeedCenterNormRegression
