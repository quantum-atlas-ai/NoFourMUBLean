module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.Basic

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- The first two rows and columns of an actual six-dimensional matrix. -/
def completionBlockE (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  H.submatrix (Fin.castAdd 4) (Fin.castAdd 4)

/-- The top-right block, with the remaining four columns in their original order. -/
def completionBlockB (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  H.submatrix (Fin.castAdd 4) (Fin.natAdd 2)

/-- The bottom-left block, with the remaining four rows in their original order. -/
def completionBlockC (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  H.submatrix (Fin.natAdd 2) (Fin.castAdd 4)

/-- The four-by-four completion block of the actual six-dimensional matrix. -/
def completionBlockD (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  H.submatrix (Fin.natAdd 2) (Fin.natAdd 2)

end QatlibDev.OpenQuestions.MUB6
