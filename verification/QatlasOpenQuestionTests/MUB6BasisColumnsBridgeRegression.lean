import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisColumnsBridge
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
open QatlibDev.OpenQuestions.MUB6

namespace Qatlib.Tests.MUB6BasisColumnsBridgeRegression

example : ∀ (n : ℕ),
    (∃ B : Fin n → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6),
      Qatlib.Concepts.UnbiasedBases.ThreeBasis.IsFamily B) ↔
    ∃ b : Fin n → Basis6, BasisMUBFamily b :=
  mub_family_exists_iff_complete_bases

example : Qatlib.MUB.FourBasesExist ↔
    ∃ b : Fin 4 → Basis6, BasisMUBFamily b :=
  four_bases_exist_iff_complete_bases

example (B C : Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6))
    (hB : Qatlib.Concepts.UnbiasedBases.ThreeBasis.OrthonormalColumns B)
    (hC : Qatlib.Concepts.UnbiasedBases.ThreeBasis.OrthonormalColumns C) (i j : Fin 6) :
    inner ℂ (basisFromColumns B hB i) (basisFromColumns C hC j) =
      Qatlib.Foundations.PureStateMath.Inner (B i) (C j) :=
  basis_from_columns_inner B C hB hC i j

example (b c : Basis6) (i j : Fin 6) :
    Qatlib.Foundations.PureStateMath.Inner (columnsFromBasis b i) (columnsFromBasis c j) =
      inner ℂ (b i) (c j) :=
  columns_from_basis_inner b c i j

/-- Actual exact lower witness, not a conditional three-matrix interface. -/
example : ∃ b : Fin 3 → Basis6, BasisMUBFamily b := three_complete_bases_exist

/-- The concrete published construction consumes the same bridge with every pair. -/
example : BasisMUBFamily
    (fun r => basisFromColumns (QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.bases r)
      (QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.bases_isFamily.1 r)) :=
  family_from_columns_mub QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.bases
    QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis.bases_isFamily

example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    Qatlib.MUB.FourBasesExist :=
  four_bases_exist_iff_complete_bases.mpr ⟨b, hb⟩

#print axioms QatlibDev.OpenQuestions.MUB6.mub_family_exists_iff_complete_bases
#print axioms QatlibDev.OpenQuestions.MUB6.three_complete_bases_exist

end Qatlib.Tests.MUB6BasisColumnsBridgeRegression
