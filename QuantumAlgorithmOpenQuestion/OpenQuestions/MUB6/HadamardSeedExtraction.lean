import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockData
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The actual dephased Hadamard matrix determines one shared seed entry,
its two four-entry tails, and both vanishing seed sums. -/
theorem dephased_hadamard_seed_extraction
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hUnit : ∀ i j, Complex.normSq (H i j) = 1)
    (hFirstRow : ∀ j, H 0 j = 1) (hFirstColumn : ∀ i, H i 0 = 1) :
    let a := H 1 1
    let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
    let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    Complex.normSq a = 1 ∧
      (∀ j, Complex.normSq (b j) = 1) ∧
      (∀ i, Complex.normSq (c i) = 1) ∧
      completionBlockE H = seedBlockE a ∧
      completionBlockB H = seedBlockB b ∧
      completionBlockC H = seedBlockC c ∧
      (1 + a + ∑ j, b j = 0) ∧ (1 + a + ∑ i, c i = 0) := by
  have hRowSum : (∑ j : Fin 6, H 1 j) = 0 := by
    have he := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 0) hRow
    dsimp only at he
    simpa [Matrix.mul_apply, hFirstRow] using he
  have hColumnSum : (∑ i : Fin 6, H i 1) = 0 := by
    have he := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 1) hColumn
    dsimp only at he
    simpa [Matrix.mul_apply, hFirstColumn] using he
  have hRowSplit : (∑ j : Fin 6, H 1 j) =
      1 + H 1 1 + ∑ j : Fin 4, H 1 (Fin.natAdd 2 j) := by
    rw [Fin.sum_univ_add (a := 2) (b := 4), Fin.sum_univ_two]
    change H 1 0 + H 1 1 + _ = _
    rw [hFirstColumn 1]
  have hColumnSplit : (∑ i : Fin 6, H i 1) =
      1 + H 1 1 + ∑ i : Fin 4, H (Fin.natAdd 2 i) 1 := by
    rw [Fin.sum_univ_add (a := 2) (b := 4), Fin.sum_univ_two]
    change H 0 1 + H 1 1 + _ = _
    rw [hFirstRow 1]
  dsimp only
  refine ⟨hUnit 1 1, (fun j => hUnit 1 (Fin.natAdd 2 j)),
    (fun i => hUnit (Fin.natAdd 2 i) 1), ?_, ?_, ?_,
    hRowSplit.symm.trans hRowSum, hColumnSplit.symm.trans hColumnSum⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · change H 0 0 = 1
      exact hFirstRow 0
    · change H 0 1 = 1
      exact hFirstRow 1
    · change H 1 0 = 1
      exact hFirstColumn 1
    · rfl
  · ext i j
    fin_cases i
    · change H 0 (Fin.natAdd 2 j) = 1
      exact hFirstRow (Fin.natAdd 2 j)
    · rfl
  · ext i j
    fin_cases j
    · change H (Fin.natAdd 2 i) 0 = 1
      exact hFirstColumn (Fin.natAdd 2 i)
    · rfl

end QuantumAlgorithm.OpenQuestions.MUB6
