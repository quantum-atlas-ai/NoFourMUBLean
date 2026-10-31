import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ComplexHadamardLinear
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Strict regression for lossless linear elimination in complex MUB6. -/
namespace Tests.MUB6LinearRegression
open QuantumAlgorithm QuantumAlgorithm.MUB
open scoped Matrix

-- The original unrestricted four-base proposition is preserved, both ways.
example : FourBasesExist ↔
    ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
    ∃ Y Z : Matrix (Fin 5) (Fin 5) ℂ,
      ReducedHadamardSystem132 P Y Z :=
  fourBasesExist_iff_linear132

-- This is an ambient coordinate count, not a dimension of the solution set.
example : Fintype.card (((Fin 4 × Fin 4) ⊕ (Fin 5 × Fin 5) ⊕
    (Fin 5 × Fin 5)) × Bool) = 132 := by norm_num

example (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    fillFirstColumns P i.castSucc j = P i j := by
  simp [fillFirstColumns]

example (X : Matrix (Fin 5) (Fin 4) ℂ)
    (h : ∀ j, (∑ i : Fin 5, X i j) = -1) :
    fillFirstColumns (fun i j => X i.castSucc j) = X :=
  fillFirstColumns_restrict X h

example (H : MatrixSix) (h : Hᴴ * H = (6 : ℂ) • (1 : MatrixSix))
    (hr : ∀ j, H 0 j = 1) (hc : ∀ i, H i 0 = 1) (i j : Fin 5) :
    (∑ k : Fin 5, H i.succ k.succ) = -1 ∧
    (∑ k : Fin 5, H k.succ j.succ) = -1 :=
  ⟨dephased_first_internal_row_sum H h hr hc i,
    dephased_first_internal_column_sum H h hr hc j⟩

example (H : MatrixSix) (h : Hᴴ * H = (6 : ℂ) • (1 : MatrixSix)) :
    H * Hᴴ = (6 : ℂ) • (1 : MatrixSix) :=
  hadamard_reverse_gram H h

example (P : Matrix (Fin 4) (Fin 4) ℂ)
    (Y Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ReducedHadamardSystem132 P Y Z) :
    IsHadamardTriple
      (extendDephasedFirst (fillFirstRows (fillFirstColumns P)))
      (extendDephasedOther (fillOtherRows Y))
      (extendDephasedOther (fillOtherRows Z)) := h

#print axioms QuantumAlgorithm.MUB.hadamard_reverse_gram
#print axioms QuantumAlgorithm.MUB.hadamard_row_sum_zero
#print axioms QuantumAlgorithm.MUB.hadamard_column_sum_zero
#print axioms QuantumAlgorithm.MUB.fillFirstRows_restrict
#print axioms QuantumAlgorithm.MUB.fillFirstColumns_restrict
#print axioms QuantumAlgorithm.MUB.linear140_first_column_sums
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_linear140
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_linear132
#print axioms QuantumAlgorithm.MUB.reduced132_normSq
#print axioms QuantumAlgorithm.MUB.reduced132_component_bounds

example (P : Matrix (Fin 4) (Fin 4) ℂ)
    (Y Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ReducedHadamardSystem132 P Y Z) (i j : Fin 4) :
    |(P i j).re| ≤ 1 ∧ |(P i j).im| ≤ 1 :=
  (reduced132_component_bounds h).1 i j

end Tests.MUB6LinearRegression
