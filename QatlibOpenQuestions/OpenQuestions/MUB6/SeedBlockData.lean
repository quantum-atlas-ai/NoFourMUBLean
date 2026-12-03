module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- The dephased two-by-two seed block; only the shared entry varies. -/
def seedBlockE (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, a]

/-- The four seed column entries have a fixed first row of ones. -/
def seedBlockB (b : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j => if i = 0 then 1 else b j

/-- The four seed row entries have a fixed first column of ones. -/
def seedBlockC (c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if j = 0 then 1 else c i

end QatlibDev.OpenQuestions.MUB6
