import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisColumnsBridge
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6BasisColumnsBridgeRegression

example : ∀ (n : ℕ),
    (∃ B : Fin n → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B) ↔
    ∃ b : Fin n → Basis6, BasisMUBFamily b :=
  mub_family_exists_iff_complete_bases

example : QuantumAlgorithm.MUB.FourBasesExist ↔
    ∃ b : Fin 4 → Basis6, BasisMUBFamily b :=
  four_bases_exist_iff_complete_bases

example (B C : Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hB : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns B)
    (hC : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns C) (i j : Fin 6) :
    inner ℂ (basisFromColumns B hB i) (basisFromColumns C hC j) =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (B i) (C j) :=
  basis_from_columns_inner B C hB hC i j

example (b c : Basis6) (i j : Fin 6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (columnsFromBasis b i) (columnsFromBasis c j) =
      inner ℂ (b i) (c j) :=
  columns_from_basis_inner b c i j

/-- Actual exact lower witness, not a conditional three-matrix interface. -/
example : ∃ b : Fin 3 → Basis6, BasisMUBFamily b := three_complete_bases_exist

/-- The concrete published construction consumes the same bridge with every pair. -/
example : BasisMUBFamily
    (fun r => basisFromColumns (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.bases r)
      (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.bases_isFamily.1 r)) :=
  family_from_columns_mub QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.bases
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.bases_isFamily

example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    QuantumAlgorithm.MUB.FourBasesExist :=
  four_bases_exist_iff_complete_bases.mpr ⟨b, hb⟩

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.mub_family_exists_iff_complete_bases
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.three_complete_bases_exist

end QuantumAlgorithm.Tests.MUB6BasisColumnsBridgeRegression
