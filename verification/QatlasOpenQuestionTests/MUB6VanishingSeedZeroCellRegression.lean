import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.VanishingSeedZeroCell
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.HadamardSeedExtraction
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6VanishingSeedZeroCellRegression

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

/-- Full G59 main type binds exactly the frozen zero-`Rs` cell bridge. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ),
  Complex.normSq a = 1 →
  (∀ i, Complex.normSq (b i) = 1) →
  (∀ i, Complex.normSq (c i) = 1) →
  (1 + a + ∑ i : Fin 4, b i = 0) →
  (1 + a + ∑ i : Fin 4, c i = 0) →
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  completionBlockE H = seedBlockE a →
  completionBlockB H = seedBlockB b →
  completionBlockC H = seedBlockC c →
  ∃ KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ,
    KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
    seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
    GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
    ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
    ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
      let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
      let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
      let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
      let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
      let U := unitaryRadianMatrix alpha t beta gamma
      let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
        (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (completionBlockD H - Dcomparison) ≤
        Real.sqrt ((0 : ℝ) ^ 2 + (6 * (Real.pi / 4)) ^ 2) :=
  @vanishing_seed_zero_radius_cell

/-! ## zeroSum endpoint seed on the certified fixture `H` -/

/-- The fixture's natural extracted seed `a = -1`, `b = c = (1,1,-1,-1)`
is a zeroSum endpoint: `1 + (-1) + 0 = 0`. -/
theorem fixture_zeroSum :
    (1 : ℂ) + (-1) + ∑ i : Fin 4, QuantumAlgorithm.Tests.MUB6CompletionFixture.c i = 0 := by
  have h : (∑ i : Fin 4, QuantumAlgorithm.Tests.MUB6CompletionFixture.c i) = (0 : ℂ) := by
    rw [Fin.sum_univ_four]
    simp [QuantumAlgorithm.Tests.MUB6CompletionFixture.c]
  rw [h]
  norm_num

/-- The certified finite Hadamard fixture supplies every G59 premise at the
zeroSum endpoint seed; the ten certificates and a real zero-`Rs` generated
cell with `N = 4` are obtained without any seed equality or projector input. -/
example :
    let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    let a := (-1 : ℂ)
    let b := QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    let c := QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    ∃ KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
        let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
        let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
        let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
        let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
        let U := unitaryRadianMatrix alpha t beta gamma
        let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
          (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (completionBlockD H - Dcomparison) ≤
          Real.sqrt ((0 : ℝ) ^ 2 + (6 * (Real.pi / 4)) ^ 2) :=
  vanishing_seed_zero_radius_cell
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H (-1)
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    QuantumAlgorithm.Tests.MUB6CompletionFixture.c
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_a_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.center_c_normSq
    fixture_zeroSum fixture_zeroSum
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block
    QuantumAlgorithm.Tests.MUB6CompletionFixture.B_block
    QuantumAlgorithm.Tests.MUB6CompletionFixture.C_block

/-! ## G45/G46 dephased Hadamard extraction feeds G59 -/

/-- Any dephased finite complex Hadamard supplies every G59 premise through
the G45/G46 extraction path; the vanishing sums are the extracted ones. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hUnit : ∀ i j, Complex.normSq (H i j) = 1)
    (hFirstRow : ∀ j, H 0 j = 1) (hFirstColumn : ∀ i, H i 0 = 1) :
    let a := H 1 1
    let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
    let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    ∃ KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      ∃ ja : Fin 2, ∃ jt : Fin 1, ∃ jb jc : Fin 4,
        let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 4)
        let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 4)
        let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 4)
        let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 4)
        let U := unitaryRadianMatrix alpha t beta gamma
        let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
          (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
            (completionBlockD H - Dcomparison) ≤
          Real.sqrt ((0 : ℝ) ^ 2 + (6 * (Real.pi / 4)) ^ 2) := by
  have h := dephased_hadamard_seed_extraction H hColumn hRow hUnit
    hFirstRow hFirstColumn
  exact vanishing_seed_zero_radius_cell H (H 1 1)
    (fun j : Fin 4 => H 1 (Fin.natAdd 2 j))
    (fun i : Fin 4 => H (Fin.natAdd 2 i) 1)
    h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
    hColumn hRow h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.vanishing_seed_zero_radius_cell

end QuantumAlgorithm.Tests.MUB6VanishingSeedZeroCellRegression
