import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionJointErrorStack
import QatlasOpenQuestionTests.MUB6CompletionFixture
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6
namespace Qatlib.Tests.MUB6JointErrorStackRegression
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
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := @completion_joint_error_stack_bound

private def dE : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
private def dB : Matrix (Fin 2) (Fin 4) ℂ := !![1, Complex.I, 0, 0; 0, 0, -Complex.I, 1]

private theorem dE_energy : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 = 2 := by
  rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  norm_num [dE, Fin.sum_univ_two, Complex.normSq]
private theorem dB_energy : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 = 4 := by
  rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  norm_num [dB, Fin.sum_univ_two, Fin.sum_univ_four, Complex.normSq]

/-- The actual nonreal Hadamard and two simultaneous complex errors consume
all three frozen outputs, with the stack indexed exactly as in the contract. -/
example :
  let H := Qatlib.Tests.MUB6CompletionFixture.H
  let R : Matrix (Fin 4) (Fin 6) ℂ :=
    H.submatrix (Fin.natAdd 2) id
  let T : Matrix (Fin 6) (Fin 2) ℂ :=
    (Matrix.fromRows dEᴴ dBᴴ).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := completion_joint_error_stack_bound _ dE dB
  Qatlib.Tests.MUB6CompletionFixture.H_row_gram

/-- Take the precise stack energy and joint bound from the main theorem. -/
example :
  let T : Matrix (Fin 6) (Fin 2) ℂ := (Matrix.fromRows dEᴴ dBᴴ).submatrix
    (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 = 6 ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC Qatlib.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt 6 := by
  have h := completion_joint_error_stack_bound Qatlib.Tests.MUB6CompletionFixture.H dE dB Qatlib.Tests.MUB6CompletionFixture.H_row_gram
  exact ⟨by simpa only [dE_energy, dB_energy, show (2 : ℝ) + 4 = 6 from by norm_num] using h.2.1,
    by simpa only [dE_energy, dB_energy, show (2 : ℝ) + 4 = 6 from by norm_num] using h.2.2⟩

/-- These actual entries detect the adjoints and simultaneous cross terms. -/
example :
    (completionBlockC Qatlib.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * dBᴴ) 0 0 =
      -Complex.I + Qatlib.Tests.MUB6CompletionFixture.omega - Complex.I * Qatlib.Tests.MUB6CompletionFixture.omegaBar ∧
    (completionBlockC Qatlib.Tests.MUB6CompletionFixture.H * dEᴴ + completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * dBᴴ) 0 1 =
      1 + Complex.I * Qatlib.Tests.MUB6CompletionFixture.omega + Qatlib.Tests.MUB6CompletionFixture.omegaBar := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Fin.sum_univ_four]
  norm_num [dE, dB, completionBlockC, completionBlockD, Qatlib.Tests.MUB6CompletionFixture.H]
  change (-((1 : ℂ) * Complex.I) + (Qatlib.Tests.MUB6CompletionFixture.omega +
      -(Qatlib.Tests.MUB6CompletionFixture.omegaBar * Complex.I)) = _) ∧
    (1 + (Qatlib.Tests.MUB6CompletionFixture.omega * Complex.I +
      Qatlib.Tests.MUB6CompletionFixture.omegaBar) = _)
  constructor <;> ring

private theorem zero_frobenius {m n : ℕ} :
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  have h := Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq (0 : Matrix (Fin m) (Fin n) ℂ)
  simp only [Matrix.zero_apply, map_zero, Finset.sum_const_zero] at h
  nlinarith [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (0 : Matrix (Fin m) (Fin n) ℂ)]

example : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC Qatlib.Tests.MUB6CompletionFixture.H * dEᴴ) ≤
    Real.sqrt 6 * Real.sqrt 2 := by
  have h := (completion_joint_error_stack_bound Qatlib.Tests.MUB6CompletionFixture.H dE 0 Qatlib.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
    zero_frobenius, zero_pow (by decide : 2 ≠ 0), dE_energy] using h

example : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * dBᴴ) ≤
    Real.sqrt 6 * Real.sqrt 4 := by
  have h := (completion_joint_error_stack_bound Qatlib.Tests.MUB6CompletionFixture.H 0 dB Qatlib.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add,
    zero_frobenius, zero_pow (by decide : 2 ≠ 0), dB_energy] using h

example : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
    (completionBlockC Qatlib.Tests.MUB6CompletionFixture.H * (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ +
      completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * (0 : Matrix (Fin 2) (Fin 4) ℂ)ᴴ) ≤ 0 := by
  have h := (completion_joint_error_stack_bound Qatlib.Tests.MUB6CompletionFixture.H 0 0 Qatlib.Tests.MUB6CompletionFixture.H_row_gram).2.2
  simpa only [zero_frobenius, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_zero, mul_zero] using h

#print axioms QatlibDev.OpenQuestions.MUB6.completion_joint_error_stack_bound
end Qatlib.Tests.MUB6JointErrorStackRegression
