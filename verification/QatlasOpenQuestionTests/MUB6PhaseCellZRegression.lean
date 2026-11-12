import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseCellZBound
import QatlasOpenQuestionTests.MUB6CompletionInverseFixture
import QatlasOpenQuestionTests.MUB6ComparisonPiecesRegression
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6
namespace Qatlib.Tests.MUB6PhaseCellZRegression

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
  (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
  (Rs mB mC : ℝ) (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ) (N : ℕ),
  Complex.normSq a = 1 →
  (∀ j, Complex.normSq (b j) = 1) →
  (∀ i, Complex.normSq (c i) = 1) →
  0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 →
  0 < mB → 0 < mC → 0 < N → 4 ∣ N →
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  seedBlockB b * KB = 0 →
  seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ →
  GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
  ‖GB‖ ≤ 1 / mB → ‖GC‖ ≤ 1 / mC →
  let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' := fun j : Fin 4 => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' := fun i : Fin 4 => c i * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
  completionBlockE H = seedBlockE a' →
  completionBlockB H = seedBlockB b' →
  completionBlockC H = seedBlockC c' →
  let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
  let m := min mB mC
  let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
  q < 6 →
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
      let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
        (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - Dcomparison) ≤
        Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) := @completion_phase_cell_z_bound

/-- Same positive-radius nonreal fixture yields the actual polar and all four
finite indices; the result uses their actual midpoint comparison matrix. -/
example : let Astar := min (2 : ℝ) (‖seedBlockE (-1 : ℂ)‖ + Qatlib.Tests.MUB6CompletionFixture.Rs)
  let m := min (1 : ℝ) (2 : ℝ)
  let q := Qatlib.Tests.MUB6CompletionFixture.Rs ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2)
  let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
  let h := Real.pi / (8 : ℝ)
  let Y := Qatlib.Tests.MUB6CompletionFixture.KCᴴ * completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * Qatlib.Tests.MUB6CompletionFixture.KB
  ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
    ∃ ja : Fin (8 / 2), ∃ jt : Fin (8 / 4), ∃ jb jc : Fin 8,
      let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (8 : ℝ))
      let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (8 : ℝ))
      let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (8 : ℝ))
      let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (8 : ℝ))
      let U := unitaryRadianMatrix alpha t beta gamma
      let Dcomparison := -((seedBlockC Qatlib.Tests.MUB6CompletionFixture.c) * (seedBlockE (-1 : ℂ))ᴴ * Qatlib.Tests.MUB6CompletionInverseFixture.GBᴴ) +
        (Real.sqrt 6 : ℝ) • (Qatlib.Tests.MUB6CompletionFixture.KC * U * Qatlib.Tests.MUB6CompletionFixture.KBᴴ)
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD Qatlib.Tests.MUB6CompletionFixture.H - Dcomparison) ≤
        Real.sqrt ((Qatlib.Tests.MUB6CompletionFixture.Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) := by
  exact completion_phase_cell_z_bound
    Qatlib.Tests.MUB6CompletionFixture.H (-1) Qatlib.Tests.MUB6CompletionFixture.b Qatlib.Tests.MUB6CompletionFixture.c Qatlib.Tests.MUB6CompletionFixture.s Qatlib.Tests.MUB6CompletionFixture.Rs 1 2
    Qatlib.Tests.MUB6CompletionFixture.KB Qatlib.Tests.MUB6CompletionFixture.KC Qatlib.Tests.MUB6CompletionInverseFixture.GB Qatlib.Tests.MUB6CompletionFixture.GC 8
    Qatlib.Tests.MUB6CompletionFixture.center_a_normSq Qatlib.Tests.MUB6CompletionFixture.center_b_normSq Qatlib.Tests.MUB6CompletionFixture.center_c_normSq
    Qatlib.Tests.MUB6CompletionFixture.radius_nonneg Qatlib.Tests.MUB6CompletionFixture.energy_bound
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    Qatlib.Tests.MUB6CompletionFixture.H_column_gram Qatlib.Tests.MUB6CompletionFixture.H_row_gram Qatlib.Tests.MUB6CompletionFixture.KB_gram Qatlib.Tests.MUB6CompletionFixture.KC_gram
    Qatlib.Tests.MUB6CompletionFixture.KB_kernel Qatlib.Tests.MUB6CompletionInverseFixture.GB_right_inverse Qatlib.Tests.MUB6CompletionInverseFixture.GB_projection
    Qatlib.Tests.MUB6CompletionFixture.GC_projection Qatlib.Tests.MUB6CompletionInverseFixture.GB_operator_bound Qatlib.Tests.MUB6CompletionFixture.GC_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.E_phase_match Qatlib.Tests.MUB6CompletionFixture.B_phase_match Qatlib.Tests.MUB6CompletionFixture.C_phase_match
    (by simpa only [Qatlib.Tests.MUB6CompletionFixture.Rs] using
      Qatlib.Tests.MUB6CompletionPhaseRegression.pi_third_q_lt_six)

/-- Zero actual phase radius still returns genuine finite cells. The kernel
midpoint error need not vanish merely because the polar error does. -/
example : let Astar := min (2 : ℝ) (‖seedBlockE (-1 : ℂ)‖ + (0 : ℝ))
  let m := min (2 : ℝ) (2 : ℝ)
  let q := (0 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2)
  let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
  let h := Real.pi / (8 : ℝ)
  let Y := Qatlib.Tests.MUB6CompletionFixture.KCᴴ * completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * Qatlib.Tests.MUB6CompletionFixture.KC
  ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
    ∃ ja : Fin (8 / 2), ∃ jt : Fin (8 / 4), ∃ jb jc : Fin 8,
      let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (8 : ℝ))
      let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (8 : ℝ))
      let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (8 : ℝ))
      let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (8 : ℝ))
      let U := unitaryRadianMatrix alpha t beta gamma
      let Dcomparison := -((seedBlockC Qatlib.Tests.MUB6CompletionFixture.c) * (seedBlockE (-1 : ℂ))ᴴ * Qatlib.Tests.MUB6CompletionFixture.GCᴴ) +
        (Real.sqrt 6 : ℝ) • (Qatlib.Tests.MUB6CompletionFixture.KC * U * Qatlib.Tests.MUB6CompletionFixture.KCᴴ)
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD Qatlib.Tests.MUB6CompletionFixture.H - Dcomparison) ≤
        Real.sqrt (((0 : ℝ) * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) := by
  have hRange : Qatlib.Tests.MUB6CompletionFixture.GC * seedBlockB Qatlib.Tests.MUB6CompletionFixture.c =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - Qatlib.Tests.MUB6CompletionFixture.KC * Qatlib.Tests.MUB6CompletionFixture.KCᴴ := by
    rw [Qatlib.Tests.MUB6ComparisonPiecesRegression.seed_B_adjoint_C]
    exact Qatlib.Tests.MUB6CompletionFixture.GC_projection
  exact completion_phase_cell_z_bound
    Qatlib.Tests.MUB6CompletionFixture.H (-1) Qatlib.Tests.MUB6CompletionFixture.c Qatlib.Tests.MUB6CompletionFixture.c (fun _ => 0) 0 2 2
    Qatlib.Tests.MUB6CompletionFixture.KC Qatlib.Tests.MUB6CompletionFixture.KC Qatlib.Tests.MUB6CompletionFixture.GC Qatlib.Tests.MUB6CompletionFixture.GC 8
    Qatlib.Tests.MUB6CompletionFixture.center_a_normSq Qatlib.Tests.MUB6CompletionFixture.center_c_normSq Qatlib.Tests.MUB6CompletionFixture.center_c_normSq
    (by norm_num) (by simp) (by norm_num) (by norm_num) (by norm_num) (by decide)
    Qatlib.Tests.MUB6CompletionFixture.H_column_gram Qatlib.Tests.MUB6CompletionFixture.H_row_gram Qatlib.Tests.MUB6CompletionFixture.KC_gram Qatlib.Tests.MUB6CompletionFixture.KC_gram
    Qatlib.Tests.MUB6CompletionFixture.KC_kernel Qatlib.Tests.MUB6ComparisonPiecesRegression.seed_inverse hRange Qatlib.Tests.MUB6CompletionFixture.GC_projection
    Qatlib.Tests.MUB6CompletionFixture.GC_operator_bound Qatlib.Tests.MUB6CompletionFixture.GC_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.E_zero_match Qatlib.Tests.MUB6CompletionFixture.B_zero_match Qatlib.Tests.MUB6CompletionFixture.C_zero_match (by norm_num)

/-- Positive radius and positive actual deficit ensure the first consumer
exercises a nonzero shared phase and a nonzero polar deficit. -/
example : Qatlib.Tests.MUB6CompletionFixture.s 1 ≠ 0 ∧
    0 < ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Qatlib.Tests.MUB6CompletionFixture.KCᴴ * completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * Qatlib.Tests.MUB6CompletionFixture.KB)ᴴ *
      (Qatlib.Tests.MUB6CompletionFixture.KCᴴ * completionBlockD Qatlib.Tests.MUB6CompletionFixture.H * Qatlib.Tests.MUB6CompletionFixture.KB)).trace.re := by
  refine ⟨?_, Qatlib.Tests.MUB6CompletionFixture.actual_deficit_trace_positive⟩
  norm_num [Qatlib.Tests.MUB6CompletionFixture.s, Real.pi_ne_zero]

#print axioms QatlibDev.OpenQuestions.MUB6.completion_phase_cell_z_bound
end Qatlib.Tests.MUB6PhaseCellZRegression
