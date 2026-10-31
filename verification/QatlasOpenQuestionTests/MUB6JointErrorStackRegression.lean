import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionJointErrorStack
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6JointErrorStackRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
  (dE : Matrix (Fin 2) (Fin 2) ℂ)
  (dB : Matrix (Fin 2) (Fin 4) ℂ),
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  let R : Matrix (Fin 4) (Fin 6) ℂ :=
    H.submatrix (Fin.natAdd 2) id
  let T : Matrix (Fin 6) (Fin 2) ℂ :=
    (Matrix.fromRows dEᴴ dBᴴ).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := @completion_joint_error_stack_bound

private def dE : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
private def dB : Matrix (Fin 2) (Fin 4) ℂ := !![1, Complex.I, 0, 0; 0, 0, -Complex.I, 1]

private theorem dE_energy : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 = 2 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  norm_num [dE, Fin.sum_univ_two, Complex.normSq]
private theorem dB_energy : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 = 4 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  norm_num [dB, Fin.sum_univ_two, Fin.sum_univ_four, Complex.normSq]

/-- The actual nonreal Hadamard and two simultaneous complex errors consume
all three frozen outputs, with the stack indexed exactly as in the contract. -/
example :
  let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
  let R : Matrix (Fin 4) (Fin 6) ℂ :=
    H.submatrix (Fin.natAdd 2) id
  let T : Matrix (Fin 6) (Fin 2) ℂ :=
    (Matrix.fromRows dEᴴ dBᴴ).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := completion_joint_error_stack_bound _ dE dB
  QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram

/-- Take the precise stack energy and joint bound from the main theorem. -/
example :
  let T : Matrix (Fin 6) (Fin 2) ℂ := (Matrix.fromRows dEᴴ dBᴴ).submatrix
    (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 = 6 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt 6 := by
  have h := completion_joint_error_stack_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H dE dB QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
  exact ⟨by simpa only [dE_energy, dB_energy, show (2 : ℝ) + 4 = 6 from by norm_num] using h.2.1,
    by simpa only [dE_energy, dB_energy, show (2 : ℝ) + 4 = 6 from by norm_num] using h.2.2⟩

/-- These actual entries detect the adjoints and simultaneous cross terms. -/
example :
    (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dBᴴ) 0 0 =
      -Complex.I + QuantumAlgorithm.Tests.MUB6CompletionFixture.omega - Complex.I * QuantumAlgorithm.Tests.MUB6CompletionFixture.omegaBar ∧
    (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dBᴴ) 0 1 =
      1 + Complex.I * QuantumAlgorithm.Tests.MUB6CompletionFixture.omega + QuantumAlgorithm.Tests.MUB6CompletionFixture.omegaBar := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Fin.sum_univ_four]
  norm_num [dE, dB, completionBlockC, completionBlockD, QuantumAlgorithm.Tests.MUB6CompletionFixture.H]
  change (-((1 : ℂ) * Complex.I) + (QuantumAlgorithm.Tests.MUB6CompletionFixture.omega +
      -(QuantumAlgorithm.Tests.MUB6CompletionFixture.omegaBar * Complex.I)) = _) ∧
    (1 + (QuantumAlgorithm.Tests.MUB6CompletionFixture.omega * Complex.I +
      QuantumAlgorithm.Tests.MUB6CompletionFixture.omegaBar) = _)
  constructor <;> ring

private theorem zero_frobenius {m n : ℕ} :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  have h := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq (0 : Matrix (Fin m) (Fin n) ℂ)
  simp only [Matrix.zero_apply, map_zero, Finset.sum_const_zero] at h
  nlinarith [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (0 : Matrix (Fin m) (Fin n) ℂ)]

example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dEᴴ) ≤
    Real.sqrt 6 * Real.sqrt 2 := by
  have h := (completion_joint_error_stack_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H dE 0 QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
    zero_frobenius, zero_pow (by decide : 2 ≠ 0), dE_energy] using h

example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * dBᴴ) ≤
    Real.sqrt 6 * Real.sqrt 4 := by
  have h := (completion_joint_error_stack_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H 0 dB QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add,
    zero_frobenius, zero_pow (by decide : 2 ≠ 0), dB_energy] using h

example : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
    (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H * (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ +
      completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * (0 : Matrix (Fin 2) (Fin 4) ℂ)ᴴ) ≤ 0 := by
  have h := (completion_joint_error_stack_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H 0 0 QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [zero_frobenius, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_zero, mul_zero] using h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_joint_error_stack_bound
end QuantumAlgorithm.Tests.MUB6JointErrorStackRegression
