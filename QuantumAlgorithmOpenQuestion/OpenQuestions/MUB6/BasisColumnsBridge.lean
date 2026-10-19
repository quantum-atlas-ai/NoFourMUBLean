import QuantumAlgorithm.Foundations.Core.MutuallyUnbiased
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryBasisBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6Model
import QuantumAlgorithmDev.Papers.OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012.CanonicalProductBases

/-! Lossless bridge between the two existing complete-basis models.
The known three-basis construction is reused, not reconstructed. -/

set_option autoImplicit false
open scoped Matrix

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Six orthonormal coordinate columns realize an actual complete ONB. -/
noncomputable def basisFromColumns
    (B : Fin 6 → QuantumAlgorithm.QState (Fin 6))
    (hB : QuantumAlgorithm.MUB.OrthonormalColumns B) : Basis6 :=
  basisFromUnitary (QuantumAlgorithm.MUB.columnMatrix B)
    (QuantumAlgorithm.MUB.columnMatrix_mem_unitary B hB)

/-- This realization preserves the exact complex inner product, not just its norm. -/
theorem basis_from_columns_inner
    (B C : Fin 6 → QuantumAlgorithm.QState (Fin 6))
    (hB : QuantumAlgorithm.MUB.OrthonormalColumns B)
    (hC : QuantumAlgorithm.MUB.OrthonormalColumns C) (i j : Fin 6) :
    inner ℂ (basisFromColumns B hB i) (basisFromColumns C hC j) =
      QuantumAlgorithm.Inner (B i) (C j) := by
  unfold basisFromColumns
  rw [basis_from_unitary_inner, QuantumAlgorithm.MUB.columnMatrix_conjTranspose_mul_apply]

/-- Every ordered unbiased pair is retained when columns are realized as ONBs. -/
theorem family_from_columns_mub {n : ℕ}
    (B : Fin n → Fin 6 → QuantumAlgorithm.QState (Fin 6))
    (hB : QuantumAlgorithm.MUB.IsFamily B) :
    BasisMUBFamily (fun r => basisFromColumns (B r) (hB.1 r)) := by
  intro r s hrs i j
  rw [basis_from_columns_inner]
  exact hB.2 r s hrs i j

/-- Coordinates of an actual ONB in the fixed standard complete basis. -/
noncomputable def columnsFromBasis (b : Basis6) :
    Fin 6 → QuantumAlgorithm.QState (Fin 6) :=
  fun j i => basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) b i j

/-- Completeness is not an extra hypothesis: the coordinate matrix is unitary. -/
theorem columns_from_basis_orthonormal (b : Basis6) :
    QuantumAlgorithm.MUB.OrthonormalColumns (columnsFromBasis b) :=
  QuantumAlgorithm.MUB.orthonormalColumns_of_unitary
    (basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) b)
    ((EuclideanSpace.basisFun (Fin 6) ℂ).toMatrix_orthonormalBasis_mem_unitary b)

/-- Reverse transport also preserves the full complex inner product. -/
theorem columns_from_basis_inner (b c : Basis6) (i j : Fin 6) :
    QuantumAlgorithm.Inner (columnsFromBasis b i) (columnsFromBasis c j) =
      inner ℂ (b i) (c j) := by
  unfold columnsFromBasis
  rw [QuantumAlgorithm.MUB.inner_matrixColumns, basis_coordinate_overlap]

/-- Reverse family transport keeps all orthonormality and all ordered pairs. -/
theorem columns_from_family_isFamily {n : ℕ}
    (b : Fin n → Basis6) (hb : BasisMUBFamily b) :
    QuantumAlgorithm.MUB.IsFamily (fun r => columnsFromBasis (b r)) := by
  refine ⟨fun r => columns_from_basis_orthonormal (b r), ?_⟩
  intro r s hrs i j
  rw [columns_from_basis_inner]
  exact hb r s hrs i j

/-- The two models express the same existence problem for every family size. -/
theorem mub_family_exists_iff_complete_bases (n : ℕ) :
    (∃ B : Fin n → Fin 6 → QuantumAlgorithm.QState (Fin 6),
      QuantumAlgorithm.MUB.IsFamily B) ↔
    ∃ b : Fin n → Basis6, BasisMUBFamily b := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨fun r => basisFromColumns (B r) (hB.1 r), family_from_columns_mub B hB⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun r => columnsFromBasis (b r), columns_from_family_isFamily b hb⟩

/-- The original unrestricted four-basis endpoint is unchanged by this bridge. -/
theorem four_bases_exist_iff_complete_bases :
    QuantumAlgorithm.MUB.FourBasesExist ↔
      ∃ b : Fin 4 → Basis6, BasisMUBFamily b :=
  mub_family_exists_iff_complete_bases 4

/-- The existing exact three-basis witness now supplies the complete-ONB lower bound. -/
theorem three_complete_bases_exist : ∃ b : Fin 3 → Basis6, BasisMUBFamily b :=
  (mub_family_exists_iff_complete_bases 3).mp QuantumAlgorithm.MUBProduct.threeBasesExist

end QuantumAlgorithm.OpenQuestions.MUB6
