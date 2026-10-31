import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionVanishingSeedJoint
import QatlasOpenQuestionTests.MUB6VanishingSeedZeroCellRegression
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6VanishingSeedJointRegression

/-! ## Full-binder binding of the derived joint cell -/

/-- The derived vanishing-seed joint cell matches the theorem type exactly. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ)
    (s : Fin 9 → ℝ) (Rs : ℝ) (N : ℕ),
    Complex.normSq a = 1 →
    (∀ j, Complex.normSq (b j) = 1) →
    (∀ i, Complex.normSq (c i) = 1) →
    (1 + a + ∑ i : Fin 4, b i = 0) →
    (1 + a + ∑ i : Fin 4, c i = 0) →
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    0 ≤ Rs → (∑ k, s k ^ 2) ≤ Rs ^ 2 →
    0 < N → 4 ∣ N →
    Rs ^ 2 * (1 + ((min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 + 6) /
      (Real.sqrt 2) ^ 2) < 6 →
    completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))) →
    completionBlockB H = seedBlockB (fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) →
    completionBlockC H = seedBlockC (fun i : Fin 4 => c i * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))) →
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      let GB : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockB b)ᴴ * ((seedBlockB b) * (seedBlockB b)ᴴ)⁻¹
      let GC : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockC c) * ((seedBlockC c)ᴴ * seedBlockC c)⁻¹
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
      let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / (Real.sqrt 2) ^ 2)
      let m := min (Real.sqrt 2) (Real.sqrt 2)
      let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
      let h := Real.pi / (N : ℝ)
      let Y := KCᴴ * completionBlockD H * KB
      ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
        V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
        ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
          let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
          let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
          let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
          let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
          let U := unitaryRadianMatrix alpha t beta gamma
          let E0 := seedBlockE a
          let C0 := seedBlockC c
          let PK := KB * KBᴴ
          let D := -(C0 * E0ᴴ * GBᴴ) +
            (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
          let R : Matrix (Fin 4) (Fin 6) ℂ :=
            (Matrix.fromCols C0 D).submatrix id
              (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
          U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
            Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 +
              (6 * h + p) ^ 2) ∧
          ‖R‖ ≤ max (Real.sqrt 6)
            (‖C0‖ * Real.sqrt (1 + (‖E0‖ / Real.sqrt 2) ^ 2)) ∧
          ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / Real.sqrt 2) ∧
          ‖D * PK‖ = Real.sqrt 6 :=
  @completion_joint_cell_of_vanishing_seed

/-! ## The uniform radius margin consumed at concrete radii -/

/-- Any radius below one keeps the threshold at the vanishing-seed scale. -/
example : (1 / 2) ^ 2 * (1 + ((min (2 : ℝ)
      (‖seedBlockE (-1)‖ + 1 / 2)) ^ 2 + 6) / (Real.sqrt 2) ^ 2) < 6 :=
  vanishing_seed_joint_q_lt_of_lt_one (-1 : ℂ) (1 / 2)
    (by norm_num) (by norm_num)

/-- The margin stays usable close to one. -/
example : (9 / 10) ^ 2 * (1 + ((min (2 : ℝ)
      (‖seedBlockE (-1)‖ + 9 / 10)) ^ 2 + 6) / (Real.sqrt 2) ^ 2) < 6 :=
  vanishing_seed_joint_q_lt_of_lt_one (-1 : ℂ) (9 / 10)
    (by norm_num) (by norm_num)

/-! ## A real positive-radius fixture instance with derived certificates -/

/-- The certified zeroSum fixture seed at a genuinely positive radius `1/2`
obtains the full joint package -- canonical Gram inverses, kernel frames,
range projections, polar comparator, generated cell and all three operator
bounds -- with no certificate supplied by hand. -/
example :
    let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    let a := (-1 : ℂ)
    let b := QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    let c := QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      let GB : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockB b)ᴴ * ((seedBlockB b) * (seedBlockB b)ᴴ)⁻¹
      let GC : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockC c) * ((seedBlockC c)ᴴ * seedBlockC c)⁻¹
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      let Astar := min (2 : ℝ) (‖seedBlockE a‖ + 1 / 2)
      let q := (1 / 2) ^ 2 * (1 + (Astar ^ 2 + 6) / (Real.sqrt 2) ^ 2)
      let m := min (Real.sqrt 2) (Real.sqrt 2)
      let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
      let h := Real.pi / (8 : ℝ)
      let Y := KCᴴ * completionBlockD H * KB
      ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
        V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
        ∃ ja : Fin 4, ∃ jt : Fin 2, ∃ jb jc : Fin 8,
          let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 8)
          let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 8)
          let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 8)
          let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 8)
          let U := unitaryRadianMatrix alpha t beta gamma
          let E0 := seedBlockE a
          let C0 := seedBlockC c
          let PK := KB * KBᴴ
          let D := -(C0 * E0ᴴ * GBᴴ) +
            (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
          let R : Matrix (Fin 4) (Fin 6) ℂ :=
            (Matrix.fromCols C0 D).submatrix id
              (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
          U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
            Real.sqrt (((1 / 2) * (Real.sqrt 6 + Astar) / m) ^ 2 +
              (6 * h + p) ^ 2) ∧
          ‖R‖ ≤ max (Real.sqrt 6)
            (‖C0‖ * Real.sqrt (1 + (‖E0‖ / Real.sqrt 2) ^ 2)) ∧
          ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / Real.sqrt 2) ∧
          ‖D * PK‖ = Real.sqrt 6 := by
  have hE : completionBlockE QuantumAlgorithm.Tests.MUB6CompletionFixture.H =
      seedBlockE ((-1 : ℂ) * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) 0 : ℂ))) := by
    have hzero : (-1 : ℂ) * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) 0 : ℂ)) = -1 := by
      simp
    rw [hzero]
    exact QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block
  have hB : completionBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.H =
      seedBlockB (fun j : Fin 4 =>
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c j * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) (Fin.castAdd 4 j).succ : ℂ))) := by
    have hzero : (fun j : Fin 4 =>
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c j * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) (Fin.castAdd 4 j).succ : ℂ))) =
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c := by
      funext j; simp
    rw [hzero]
    exact QuantumAlgorithm.Tests.MUB6CompletionFixture.B_block
  have hC : completionBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.H =
      seedBlockC (fun i : Fin 4 =>
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c i * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) (Fin.natAdd 4 i).succ : ℂ))) := by
    have hzero : (fun i : Fin 4 =>
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c i * Complex.exp
        (Complex.I * ((fun _ : Fin 9 => (0 : ℝ)) (Fin.natAdd 4 i).succ : ℂ))) =
        QuantumAlgorithm.Tests.MUB6CompletionFixture.c := by
      funext i; simp
    rw [hzero]
    exact QuantumAlgorithm.Tests.MUB6CompletionFixture.C_block
  exact completion_joint_cell_of_vanishing_seed
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H (-1)
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    (fun _ : Fin 9 => (0 : ℝ)) (1 / 2) 8
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    QuantumAlgorithm.Tests.MUB6VanishingSeedZeroCellRegression.fixture_zeroSum
    QuantumAlgorithm.Tests.MUB6VanishingSeedZeroCellRegression.fixture_zeroSum
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    (by norm_num)
    (by simp)
    (by norm_num) (by decide)
    (vanishing_seed_joint_q_lt_of_lt_one (-1 : ℂ) (1 / 2)
      (by norm_num) (by norm_num))
    hE hB hC

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.vanishing_seed_joint_q_lt_of_lt_one
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_joint_cell_of_vanishing_seed

end QuantumAlgorithm.Tests.MUB6VanishingSeedJointRegression
