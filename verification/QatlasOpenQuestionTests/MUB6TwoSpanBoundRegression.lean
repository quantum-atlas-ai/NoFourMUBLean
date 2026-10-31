import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionTwoSpanBound
import QatlasOpenQuestionTests.MUB6ComparisonPiecesRegression
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.Tests.MUB6ComparisonPiecesRegression
namespace QuantumAlgorithm.Tests.MUB6TwoSpanBoundRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
  (E0 : Matrix (Fin 2) (Fin 2) ℂ)
  (B0 : Matrix (Fin 2) (Fin 4) ℂ)
  (C0 : Matrix (Fin 4) (Fin 2) ℂ)
  (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ)
  (U : Matrix (Fin 2) (Fin 2) ℂ) (m A : ℝ),
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  B0 * KB = 0 →
  B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ →
  GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
  0 < m → 0 ≤ A →
  ‖E0‖ ≤ A → ‖completionBlockE H‖ ≤ A →
  ‖GB‖ ≤ 1 / m → ‖GC‖ ≤ 1 / m →
  let E := completionBlockE H
  let B := completionBlockB H
  let C := completionBlockC H
  let Dactual := completionBlockD H
  let dE := E - E0
  let dB := B - B0
  let dC := C - C0
  let PK := KB * KBᴴ
  let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
  let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
  let Dcomparison := -(C0 * E0ᴴ * GBᴴ) +
    (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
  let Z := Dactual - Dcomparison
  QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
      ((Real.sqrt 6 + A) / m) ^ 2 *
        (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2) := @completion_two_span_square_bound

private theorem actual_E_bound : ‖completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H‖ ≤ 2 := by
  have h := seed_phase_operator_bound (-1) (fun _ => 0) 0
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq (by norm_num) (by simp)
  rw [QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block]
  simpa using h.trans (min_le_left _ _)

/-- Actual nonreal H and different centers: both nonzero spans obey the joint bound.
The comparison parameter is arbitrary, including 0 and nonunitary 2I. -/
private theorem different_centers (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let E0 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B0 := J0ᴴ
    let C0 := J2
    let PK := J2 * J2ᴴ
    let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
    let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - J0 * J0ᴴ
    let Z := completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H -
      (-(C0 * E0ᴴ * J0ᴴ) + (Real.sqrt 6 : ℝ) • (J0 * U * J2ᴴ))
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
        (Real.sqrt 6 + 2) ^ 2 *
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H - E0) ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H - B0) ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H - C0) ^ 2) := by
  have hg0 : ‖J0‖ ≤ 1 := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le J0_gram
  have hg2 : ‖J2‖ ≤ 1 := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le J2_gram
  have he0 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ (2 : ℝ) := by
    have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
    have hi := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le hI
    exact hi.trans (by norm_num)
  simpa using completion_two_span_square_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H 1 J0ᴴ J2 J2 J0 J0 J2 U 1 2
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram J2_gram J0_gram J0_J2
    J0_gram J0_complement J2_complement (by norm_num) (by norm_num)
    he0 actual_E_bound (by simpa using hg0) (by simpa using hg2)

example := different_centers (0 : Matrix (Fin 2) (Fin 2) ℂ)
example := different_centers ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Same U=0 fixture has two certified nonzero entries, detecting mixed terms. -/
example : (Z * PB) 0 0 = QuantumAlgorithm.Tests.MUB6CompletionFixture.omega ∧ (PC * Z * PK) 2 2 = -QuantumAlgorithm.Tests.MUB6CompletionFixture.omega :=
  ⟨three_piece_entries.1, three_piece_entries.2.1⟩

/-- Zero actual displacements consume the main bound with every U. -/
private theorem zero_displacement_bound (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let K := QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let PK := K * Kᴴ
    let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
    let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ
    let Z0 := completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H -
      (-(seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c * (seedBlockE (-1))ᴴ * QuantumAlgorithm.Tests.MUB6CompletionFixture.GCᴴ) +
        (Real.sqrt 6 : ℝ) • (K * U * Kᴴ))
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z0 * PB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z0 * PK) ^ 2 ≤ 0 := by
  have hRange : QuantumAlgorithm.Tests.MUB6CompletionFixture.GC * seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - QuantumAlgorithm.Tests.MUB6CompletionFixture.KC * QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ := by
    rw [seed_B_adjoint_C]
    exact QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection
  have he0 : ‖seedBlockE (-1)‖ ≤ 2 := by
    rw [← QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block]
    exact actual_E_bound
  have h := completion_two_span_square_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.H (seedBlockE (-1))
    (seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c) (seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c) QuantumAlgorithm.Tests.MUB6CompletionFixture.KC QuantumAlgorithm.Tests.MUB6CompletionFixture.KC QuantumAlgorithm.Tests.MUB6CompletionFixture.GC QuantumAlgorithm.Tests.MUB6CompletionFixture.GC U 2 2
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_kernel
    seed_inverse hRange QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection (by norm_num) (by norm_num)
    he0 actual_E_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_operator_bound QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_operator_bound
  dsimp only at h
  rw [QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block, QuantumAlgorithm.Tests.MUB6CompletionFixture.B_block, QuantumAlgorithm.Tests.MUB6CompletionFixture.C_block] at h
  have hz (n k : ℕ) : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (0 : Matrix (Fin n) (Fin k) ℂ) = 0 := by
    have hs := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq (0 : Matrix (Fin n) (Fin k) ℂ)
    simp only [Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero] at hs
    nlinarith [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (0 : Matrix (Fin n) (Fin k) ℂ)]
  simpa only [sub_self, hz, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, mul_zero] using h

example := zero_displacement_bound ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_two_span_square_bound
end QuantumAlgorithm.Tests.MUB6TwoSpanBoundRegression
