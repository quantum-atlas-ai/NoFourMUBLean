module

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The published 6-by-6 table of cubic phase exponents in Tao's matrix

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
open Matrix
open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6.TaoGram

/-- Exponents of the third root of unity at the Tao centre, in upstream row order. -/
def exponent : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,0,0,0,0,0; 0,0,1,1,2,2; 0,1,0,2,2,1;
     0,1,2,0,1,2; 0,2,2,1,0,1; 0,2,1,2,1,0]

end QatlibDev.OpenQuestions.MUB6.TaoGram
