import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonJointConsumer
import QatlasOpenQuestionTests.MUB6ComparisonMidpointConsumerRegression
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6

namespace Qatlib.Tests.MUB6CombinedCellRegression

/-- Full-binder regression: all bounds share the exact same four finite indices. -/
example
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (Rs mB mC : ℝ) (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ) (N : ℕ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hRs : 0 ≤ Rs) (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hmB : 0 < mB) (hmC : 0 < mC) (hN : 0 < N) (hfour : 4 ∣ N)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hCRange : (seedBlockC c)ᴴ * KC = 0)
    (hProjection : GC * (seedBlockC c)ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
    (hKernel : seedBlockB b * KB = 0)
    (hInverse : seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hGBFormula : GB = (seedBlockB b)ᴴ * (seedBlockB b * (seedBlockB b)ᴴ)⁻¹)
    (hGB : ‖GB‖ ≤ 1 / mB) (hGC : ‖GC‖ ≤ 1 / mC) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    let b' := fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun i : Fin 4 => c i * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
    completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' →
    let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
    let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
    q < 6 →
    let m := min mB mC
    let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
    let h := Real.pi / (N : ℝ)
    let Y := KCᴴ * completionBlockD H * KB
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
      ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
        let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
        let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
        let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
        let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
        let U := unitaryRadianMatrix alpha t beta gamma
        let E0 := seedBlockE a
        let C0 := seedBlockC c
        let PK := KB * KBᴴ
        let D := -(C0 * E0ᴴ * GBᴴ) + (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        let R : Matrix (Fin 4) (Fin 6) ℂ :=
          (Matrix.fromCols C0 D).submatrix id
            (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
          Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) ∧
        ‖R‖ ≤ max (Real.sqrt 6)
          (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
        ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
        ‖D * PK‖ = Real.sqrt 6 :=
  completion_phase_cell_z_and_operator_bounds H a b c s Rs mB mC KB KC GB GC N
    ha hb hc hRs hEnergy hmB hmC hN hfour hColumn hRow hKB hKC hCRange
    hProjection hKernel hInverse hGBFormula hGB hGC

/-- A real π/3, N=8 fixture obtains distance and operator bounds at one cell. -/
example :
    let H := Qatlib.Tests.MUB6CompletionFixture.H
    let a := (-1 : ℂ)
    let c := Qatlib.Tests.MUB6CompletionFixture.c
    let Rs := Qatlib.Tests.MUB6CompletionFixture.Rs
    let mB := (1 : ℝ)
    let mC := (2 : ℝ)
    let N := (8 : ℕ)
    let KB := Qatlib.Tests.MUB6CompletionFixture.KB
    let KC := Qatlib.Tests.MUB6CompletionFixture.KC
    let GB := Qatlib.Tests.MUB6CompletionInverseFixture.GB
    let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
    let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
    let m := min mB mC
    let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
    let h := Real.pi / (N : ℝ)
    let Y := KCᴴ * completionBlockD H * KB
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
      ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
        let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
        let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
        let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
        let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
        let U := unitaryRadianMatrix alpha t beta gamma
        let E0 := seedBlockE a
        let C0 := seedBlockC c
        let PK := KB * KBᴴ
        let D := -(C0 * E0ᴴ * GBᴴ) + (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        let R : Matrix (Fin 4) (Fin 6) ℂ :=
          (Matrix.fromCols C0 D).submatrix id
            (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
          Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) ∧
        ‖R‖ ≤ max (Real.sqrt 6)
          (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
        ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
        ‖D * PK‖ = Real.sqrt 6 :=
  completion_phase_cell_z_and_operator_bounds
    Qatlib.Tests.MUB6CompletionFixture.H (-1)
    Qatlib.Tests.MUB6CompletionFixture.b
    Qatlib.Tests.MUB6CompletionFixture.c
    Qatlib.Tests.MUB6CompletionFixture.s
    Qatlib.Tests.MUB6CompletionFixture.Rs 1 2
    Qatlib.Tests.MUB6CompletionFixture.KB
    Qatlib.Tests.MUB6CompletionFixture.KC
    Qatlib.Tests.MUB6CompletionInverseFixture.GB
    Qatlib.Tests.MUB6CompletionFixture.GC 8
    Qatlib.Tests.MUB6CompletionFixture.center_a_normSq
    Qatlib.Tests.MUB6CompletionFixture.center_b_normSq
    Qatlib.Tests.MUB6CompletionFixture.center_c_normSq
    Qatlib.Tests.MUB6CompletionFixture.radius_nonneg
    Qatlib.Tests.MUB6CompletionFixture.energy_bound
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    Qatlib.Tests.MUB6CompletionFixture.H_column_gram
    Qatlib.Tests.MUB6CompletionFixture.H_row_gram
    Qatlib.Tests.MUB6CompletionFixture.KB_gram
    Qatlib.Tests.MUB6CompletionFixture.KC_gram
    Qatlib.Tests.MUB6ComparisonMidpointConsumerRegression.fixture_C0_adjoint_KC
    Qatlib.Tests.MUB6CompletionFixture.GC_projection
    Qatlib.Tests.MUB6CompletionFixture.KB_kernel
    Qatlib.Tests.MUB6CompletionInverseFixture.GB_right_inverse
    Qatlib.Tests.MUB6ComparisonMidpointConsumerRegression.fixture_GB_formula
    Qatlib.Tests.MUB6CompletionInverseFixture.GB_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.GC_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.E_phase_match
    Qatlib.Tests.MUB6CompletionFixture.B_phase_match
    Qatlib.Tests.MUB6CompletionFixture.C_phase_match
    (by simpa only [Qatlib.Tests.MUB6CompletionFixture.Rs] using
      Qatlib.Tests.MUB6CompletionPhaseRegression.pi_third_q_lt_six)

#print axioms QatlibDev.OpenQuestions.MUB6.completion_phase_cell_z_and_operator_bounds

end Qatlib.Tests.MUB6CombinedCellRegression
