module

public import QatlibOpenQuestions.OpenQuestions.MUB6.BasisMatrixData
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- Map the complete standard orthonormal basis by the actual unitary operator.
The resulting basis vectors are required to be identified with matrix columns. -/
noncomputable def basisFromUnitary {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℂ).map
    (Unitary.linearIsometryEquiv
      (⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) U,
        Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) hU⟩ :
        unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))))

end QatlibDev.OpenQuestions.MUB6
