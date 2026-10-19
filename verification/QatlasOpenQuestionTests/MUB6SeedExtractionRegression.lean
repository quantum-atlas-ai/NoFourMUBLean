import QatlasOpenQuestionTests.MUB6CompletionFixture
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.HadamardSeedExtraction
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FourBasisDephasing

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6SeedExtractionRegression

/-- The complete actual-H extraction type has no assumed seed equalities or sums. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ),
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  (∀ i j, Complex.normSq (H i j) = 1) →
  (∀ j, H 0 j = 1) → (∀ i, H i 0 = 1) →
  let a := H 1 1
  let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
  let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
  Complex.normSq a = 1 ∧
  (∀ j, Complex.normSq (b j) = 1) ∧
  (∀ i, Complex.normSq (c i) = 1) ∧
  completionBlockE H = seedBlockE a ∧
  completionBlockB H = seedBlockB b ∧
  completionBlockC H = seedBlockC c ∧
  (1 + a + ∑ j, b j = 0) ∧ (1 + a + ∑ i, c i = 0) := @dephased_hadamard_seed_extraction

/-- Original arbitrary four bases supply the actual H prerequisites via G45;
G46 then supplies the shared seed and both vanishing sums. -/
example (bs : Fin 4 → Basis6) (hbs : BasisMUBFamily bs) :
    ∃ (H : Matrix (Fin 6) (Fin 6) ℂ) (bs' : Fin 4 → Basis6),
      BasisMUBFamily bs' ∧ bs' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
      H = (Real.sqrt 6 : ℝ) •
        basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (bs' 1) ∧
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
  rcases four_basis_dephased_hadamard_representation bs hbs with
    ⟨hColumn, hRow, hEntry, hFirstRow, hFirstColumn, _, hH, _, _,
      bs', hFamily, hStandard, hCoords⟩
  let H0 : Matrix (Fin 6) (Fin 6) ℂ :=
    (Real.sqrt 6 : ℝ) • basisCoordinateMatrix (bs 0) (bs 1)
  let H : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.diagonal (fun i => (starRingEnd ℂ) (H0 i 0)) * H0 *
      Matrix.diagonal (fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j))
  refine ⟨H, bs', hFamily, hStandard, ?_, ?_⟩
  · rw [hCoords]
    exact hH
  · exact dephased_hadamard_seed_extraction _ hColumn hRow hEntry hFirstRow hFirstColumn

/-- A certified finite complex Hadamard supplies every extraction premise;
none of its seed equalities or vanishing sums is supplied as an input. -/
example :
    let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
    let a := H 1 1
    let b := fun j : Fin 4 => H 1 (Fin.natAdd 2 j)
    let c := fun i : Fin 4 => H (Fin.natAdd 2 i) 1
    Complex.normSq a = 1 ∧
    (∀ j, Complex.normSq (b j) = 1) ∧
    (∀ i, Complex.normSq (c i) = 1) ∧
    completionBlockE H = seedBlockE a ∧
    completionBlockB H = seedBlockB b ∧
    completionBlockC H = seedBlockC c ∧
    (1 + a + ∑ j, b j = 0) ∧ (1 + a + ∑ i, c i = 0) :=
  dephased_hadamard_seed_extraction _
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_entry_normSq
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_first_row
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_first_column

/-- This actual fixture has a nonreal entry, not merely a real sign table. -/
example : 0 < (QuantumAlgorithm.Tests.MUB6CompletionFixture.H 2 2).im := by
  change 0 < QuantumAlgorithm.Tests.MUB6CompletionFixture.omega.im
  norm_num [QuantumAlgorithm.Tests.MUB6CompletionFixture.omega,
    Complex.div_im, Complex.mul_im, Complex.I_re, Complex.I_im]

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.dephased_hadamard_seed_extraction

end QuantumAlgorithm.Tests.MUB6SeedExtractionRegression
