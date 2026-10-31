import QatlasOpenQuestionTests.MUB6CompletionFixture
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseDeficitBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.PolarComparator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6CompletionPhaseRegression

/-- Bind every actual-H, shared-phase, center and frame obligation. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
  (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs mC : ℝ)
  (KB KC GC : Matrix (Fin 4) (Fin 2) ℂ),
  Complex.normSq a = 1 →
  (∀ j, Complex.normSq (b j) = 1) →
  (∀ j, Complex.normSq (c j) = 1) →
  0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 → 0 < mC →
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  KBᴴ * KB = 1 → KCᴴ * KC = 1 →
  seedBlockB b * KB = 0 →
  GC * (seedBlockC c)ᴴ =
    (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
  ‖GC‖ ≤ 1 / mC →
  let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' := fun j : Fin 4 => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' := fun j : Fin 4 => c j * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
  completionBlockE H = seedBlockE a' →
  completionBlockB H = seedBlockB b' →
  completionBlockC H = seedBlockC c' →
  let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
  let Y := KCᴴ * completionBlockD H * KB
  let Q := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y
  Q.PosSemidef ∧
    Q.trace.re ≤ Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2) := @completion_phase_deficit_trace_bound

/-- The π/3 radius lies strictly below the source polar threshold using a
proved rational upper bound for π and the actual Astar cap. -/
theorem pi_third_q_lt_six :
    let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + Real.pi / 3)
    (Real.pi / 3) ^ 2 * (1 + (Astar ^ 2 + 6) / 2 ^ 2) < 6 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + Real.pi / 3)
  have hA0 : 0 ≤ Astar := le_min (by norm_num)
    (add_nonneg (norm_nonneg _) (by positivity))
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hAsq : Astar ^ 2 ≤ 4 := by nlinarith
  have hPi : Real.pi < (63 / 20 : ℝ) := by
    calc
      Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      _ = (63 / 20 : ℝ) := by norm_num
  have hPiSq : Real.pi ^ 2 < (63 / 20 : ℝ) ^ 2 := by
    nlinarith [Real.pi_pos]
  have hCoef : 1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2 ≤ 7 / 2 := by
    nlinarith
  change (Real.pi / 3) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6
  calc
    _ ≤ (Real.pi / 3) ^ 2 * (7 / 2) :=
      mul_le_mul_of_nonneg_left hCoef (sq_nonneg _)
    _ < 6 := by nlinarith

private theorem actual_phased_deficit :
    let Y := QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ *
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H *
      QuantumAlgorithm.Tests.MUB6CompletionFixture.KB
    let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + Real.pi / 3)
    let Q := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y
    Q.PosSemidef ∧ Q.trace.re ≤
      (Real.pi / 3) ^ 2 * (1 + (Astar ^ 2 + 6) / 2 ^ 2) := by
  exact completion_phase_deficit_trace_bound
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H (-1)
    QuantumAlgorithm.Tests.MUB6CompletionFixture.b
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    QuantumAlgorithm.Tests.MUB6CompletionFixture.s
    QuantumAlgorithm.Tests.MUB6CompletionFixture.Rs 2
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KB
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_b_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.radius_nonneg
    QuantumAlgorithm.Tests.MUB6CompletionFixture.energy_bound
    QuantumAlgorithm.Tests.MUB6CompletionFixture.inverse_parameter_pos
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KB_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KB_kernel
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_operator_bound
    QuantumAlgorithm.Tests.MUB6CompletionFixture.E_phase_match
    QuantumAlgorithm.Tests.MUB6CompletionFixture.B_phase_match
    QuantumAlgorithm.Tests.MUB6CompletionFixture.C_phase_match

/-- The same actual Q has positive trace while G44 bounds it by q;
its input instance therefore tests a genuinely nonzero deficit. -/
example :
    let Y := QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ *
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H *
      QuantumAlgorithm.Tests.MUB6CompletionFixture.KB
    let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + Real.pi / 3)
    let Q := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y
    Q.PosSemidef ∧ 0 < Q.trace.re ∧ Q.trace.re ≤
      (Real.pi / 3) ^ 2 * (1 + (Astar ^ 2 + 6) / 2 ^ 2) :=
  ⟨actual_phased_deficit.1,
    QuantumAlgorithm.Tests.MUB6CompletionFixture.actual_deficit_trace_positive,
    actual_phased_deficit.2⟩

/-- A real π/3 displacement instance consumes G44's own PSD/trace outputs
and the strict rational π bound to construct an actual polar unitary. -/
example :
    let Y := QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ *
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H *
      QuantumAlgorithm.Tests.MUB6CompletionFixture.KB
    let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + Real.pi / 3)
    let q := (Real.pi / 3) ^ 2 * (1 + (Astar ^ 2 + 6) / 2 ^ 2)
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤
        q / (Real.sqrt 6 + Real.sqrt (6 - q)) := by
  exact polar_deficit_comparator _ (by norm_num)
    actual_phased_deficit.1 actual_phased_deficit.2 pi_third_q_lt_six

/-- The displacement used above really is nonzero. -/
example : QuantumAlgorithm.Tests.MUB6CompletionFixture.s 1 ≠ 0 := by
  change Real.pi / 3 ≠ 0
  exact div_ne_zero Real.pi_pos.ne' (by norm_num)

private theorem actual_zero_deficit :
    let Y := QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ *
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H *
      QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let Q := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y
    Q.PosSemidef ∧ Q.trace.re ≤ 0 := by
  have h := completion_phase_deficit_trace_bound
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H (-1)
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    (0 : Fin 9 → ℝ) 0 2
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    (by norm_num) QuantumAlgorithm.Tests.MUB6CompletionFixture.zero_energy
    QuantumAlgorithm.Tests.MUB6CompletionFixture.inverse_parameter_pos
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_kernel
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection
    QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_operator_bound
    QuantumAlgorithm.Tests.MUB6CompletionFixture.E_zero_match
    QuantumAlgorithm.Tests.MUB6CompletionFixture.B_zero_match
    QuantumAlgorithm.Tests.MUB6CompletionFixture.C_zero_match
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using h

/-- Zero displacement calls the same trace theorem with the correct center
kernel frame KC, then consumes its outputs through polar at zero error. -/
example :
    let Y := QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ *
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H *
      QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ 0 := by
  have h := polar_deficit_comparator _ (by norm_num : (0 : ℝ) < 6)
    actual_zero_deficit.1 actual_zero_deficit.2 (by norm_num : (0 : ℝ) < 6)
  simpa only [zero_div] using h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_phase_deficit_trace_bound

end QuantumAlgorithm.Tests.MUB6CompletionPhaseRegression
