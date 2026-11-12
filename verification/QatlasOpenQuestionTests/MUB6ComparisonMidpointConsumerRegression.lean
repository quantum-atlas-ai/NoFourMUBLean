import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonMidpointConsumer
import QatlasOpenQuestionTests.MUB6CompletionInverseFixture
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QatlibDev.OpenQuestions.MUB6

namespace Qatlib.Tests.MUB6ComparisonMidpointConsumerRegression

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

/-! ## Full frozen type bound by `@` -/

/-- Full frozen main type including the extra GC / C0†KC premises, bound by `@`. -/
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
  (seedBlockC c)ᴴ * KC = 0 →
  GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
  seedBlockB b * KB = 0 →
  seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  GB = (seedBlockB b)ᴴ * (seedBlockB b * (seedBlockB b)ᴴ)⁻¹ →
  ‖GB‖ ≤ 1 / mB →
  ‖GC‖ ≤ 1 / mC →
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
  ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
    let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
    let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
    let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
    let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
    let U := unitaryRadianMatrix alpha t beta gamma
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    let E0 := seedBlockE a
    let C0 := seedBlockC c
    let PK := KB * KBᴴ
    let Ds := -(C0 * E0ᴴ * GBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
    let D := Ds + Dk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols C0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    ‖R‖ ≤ max (Real.sqrt 6)
        (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
    ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
    ‖D * PK‖ = Real.sqrt 6 :=
  @completion_comparison_operator_bound_at_generated_midpoint

/-! ## Fixture certificates for the extra premises -/

/-- The fixture `c` is real-valued, so `(seedBlockC c)ᴴ` reduces to `seedBlockB c`. -/
private theorem fixture_seedBlockC_adjoint :
    (seedBlockC Qatlib.Tests.MUB6CompletionFixture.c)ᴴ =
      seedBlockB Qatlib.Tests.MUB6CompletionFixture.c := by
  ext i j
  simp only [Matrix.conjTranspose_apply, seedBlockC, seedBlockB]
  fin_cases i <;> fin_cases j <;>
    simp [Qatlib.Tests.MUB6CompletionFixture.c]

/-- The fixture C0†KC = 0 range condition, from the real-c kernel. -/
theorem fixture_C0_adjoint_KC :
    (seedBlockC Qatlib.Tests.MUB6CompletionFixture.c)ᴴ *
      Qatlib.Tests.MUB6CompletionFixture.KC = 0 := by
  rw [fixture_seedBlockC_adjoint]
  exact Qatlib.Tests.MUB6CompletionFixture.KC_kernel

/-- The fixture GB formula required by G57. -/
theorem fixture_GB_formula :
    Qatlib.Tests.MUB6CompletionInverseFixture.GB =
      (seedBlockB Qatlib.Tests.MUB6CompletionFixture.b)ᴴ *
        (seedBlockB Qatlib.Tests.MUB6CompletionFixture.b *
          (seedBlockB Qatlib.Tests.MUB6CompletionFixture.b)ᴴ)⁻¹ := by
  rw [Qatlib.Tests.MUB6CompletionInverseFixture.GB_inverse,
    Qatlib.Tests.MUB6CompletionInverseFixture.MB_eq_adjoint,
    Matrix.conjTranspose_conjTranspose]

/-! ## π/3 actual fixture consumes the generated midpoint and the three bounds -/

/-- Positive-radius π/3 nonreal fixture: the actual generated midpoint is a
genuine unitaryGroup member and carries the three source operator bounds. -/
example :
    ∃ ja : Fin (8 / 2), ∃ jt : Fin (8 / 4), ∃ jb jc : Fin 8,
      let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (8 : ℝ))
      let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (8 : ℝ))
      let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (8 : ℝ))
      let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (8 : ℝ))
      let U := unitaryRadianMatrix alpha t beta gamma
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      let E0 := seedBlockE (-1 : ℂ)
      let C0 := seedBlockC Qatlib.Tests.MUB6CompletionFixture.c
      let PK := Qatlib.Tests.MUB6CompletionFixture.KB *
        Qatlib.Tests.MUB6CompletionFixture.KBᴴ
      let Ds := -(C0 * E0ᴴ *
        Qatlib.Tests.MUB6CompletionInverseFixture.GBᴴ)
      let Dk := (Real.sqrt 6 : ℝ) •
        (Qatlib.Tests.MUB6CompletionFixture.KC * U *
          Qatlib.Tests.MUB6CompletionFixture.KBᴴ)
      let D := Ds + Dk
      let R : Matrix (Fin 4) (Fin 6) ℂ :=
        (Matrix.fromCols C0 D).submatrix id
          (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
      ‖R‖ ≤ max (Real.sqrt 6)
          (‖C0‖ * Real.sqrt (1 + (‖E0‖ / (1 : ℝ)) ^ 2)) ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / (1 : ℝ)) ∧
      ‖D * PK‖ = Real.sqrt 6 :=
  completion_comparison_operator_bound_at_generated_midpoint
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
    fixture_C0_adjoint_KC
    Qatlib.Tests.MUB6CompletionFixture.GC_projection
    Qatlib.Tests.MUB6CompletionFixture.KB_kernel
    Qatlib.Tests.MUB6CompletionInverseFixture.GB_right_inverse
    fixture_GB_formula
    Qatlib.Tests.MUB6CompletionInverseFixture.GB_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.GC_operator_bound
    Qatlib.Tests.MUB6CompletionFixture.E_phase_match
    Qatlib.Tests.MUB6CompletionFixture.B_phase_match
    Qatlib.Tests.MUB6CompletionFixture.C_phase_match
    (by simpa only [Qatlib.Tests.MUB6CompletionFixture.Rs] using
      Qatlib.Tests.MUB6CompletionPhaseRegression.pi_third_q_lt_six)

#print axioms QatlibDev.OpenQuestions.MUB6.completion_comparison_operator_bound_at_generated_midpoint

end Qatlib.Tests.MUB6ComparisonMidpointConsumerRegression
