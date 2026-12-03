module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- Four complex coordinates carry the Euclidean norm used by the explicit
Frobenius quantity. The real parameter path uses the natural real scalar action. -/
noncomputable def unitaryCoordinates (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 (fun ij => A ij.1 ij.2)

end QatlibDev.OpenQuestions.MUB6
