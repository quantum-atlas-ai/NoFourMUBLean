import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseDeficitBound
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6CrossDisplacementRegression

example : ∀ (E : Matrix (Fin 2) (Fin 2) ℂ)
  (dB : Matrix (Fin 2) (Fin 4) ℂ)
  (dC : Matrix (Fin 4) (Fin 2) ℂ)
  (D : Matrix (Fin 4) (Fin 4) ℂ) (A : ℝ),
  ‖E‖ ≤ A → ‖D‖ ≤ Real.sqrt 6 →
  QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(Eᴴ * dB) - dCᴴ * D) ≤
    A * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB +
      Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC := @completion_cross_displacement_frobenius_bound

private theorem actual_E_bound : ‖completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H‖ ≤ 2 := by
  have h := seed_phase_operator_bound (-1) (fun _ => 0) 0
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq (by norm_num) (by simp)
  have hc : ‖seedBlockE (-1)‖ ≤ 2 := by
    simpa using h.trans (min_le_left _ _)
  rw [QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block]
  exact hc

/-- The actual nonreal Hadamard supplies both operator bounds. Its two
simultaneously nonzero error matrices retain the source product directions. -/
example :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (-((completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H)ᴴ * (Complex.I • completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H)) -
        (((2 : ℂ) * Complex.I) • completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H)ᴴ * completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H) ≤
      2 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((Complex.I • completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H)) +
        Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (((2 : ℂ) * Complex.I) • completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H) := by
  exact completion_cross_displacement_frobenius_bound
    (completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H) ((Complex.I • completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H))
    (((2 : ℂ) * Complex.I) • completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H) (completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H) 2
    actual_E_bound (completion_block_operator_bound _
      QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram)

example :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (-((completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H)ᴴ * (0 : Matrix (Fin 2) (Fin 4) ℂ)) -
        (0 : Matrix (Fin 4) (Fin 2) ℂ)ᴴ * completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H) ≤
      2 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin 2) (Fin 4) ℂ) +
        Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin 4) (Fin 2) ℂ) := by
  exact completion_cross_displacement_frobenius_bound
    (completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H) 0 0 (completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H) 2
    actual_E_bound (completion_block_operator_bound _
      QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram)

/-- Both error matrices have a proved nonreal entry in the same consumer. -/
example : ((Complex.I • completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H) 0 0).im = 1 ∧
    ((((2 : ℂ) * Complex.I) • completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H) 0 0).im = 2 := by
  rw [QuantumAlgorithm.Tests.MUB6CompletionFixture.B_block,
    QuantumAlgorithm.Tests.MUB6CompletionFixture.C_block]
  norm_num [Matrix.smul_apply, seedBlockB, seedBlockC]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_cross_displacement_frobenius_bound
end QuantumAlgorithm.Tests.MUB6CrossDisplacementRegression
