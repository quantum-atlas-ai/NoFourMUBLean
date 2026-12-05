module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace Qatlib.ResolventCompiler.ScalarSourceBudgetCast
section
open scoped Classical Matrix.Norms.L2Operator ENNReal
open Matrix
open scoped Classical ENNReal


theorem source_error_cast (f h θ ξ : ℚ) (H : ξ ≤ θ*f*h/(2^25)) :
    (ξ : ℝ) ≤ (θ : ℝ)*(f : ℝ)*(h : ℝ)/(2^25) := by
  have H' : (ξ : ℝ) ≤ ((θ*f*h/(2^25) : ℚ) : ℝ) := (Rat.cast_le (K:=ℝ)).mpr H
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using! H'

end
end Qatlib.ResolventCompiler.ScalarSourceBudgetCast
