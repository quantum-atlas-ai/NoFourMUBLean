module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false

namespace Qatlib.FrequencySectorSimilarityCandidate
section
open scoped Matrix.Norms.L2Operator
open Matrix


def conjugateBranch (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id ℂ

end
end Qatlib.FrequencySectorSimilarityCandidate

namespace Qatlib.FrequencySectorSimilarityCandidate
section
open scoped Matrix.Norms.L2Operator
open Matrix


theorem conjugateBranch_norm (b : Bool) (z : ℂ) : ‖conjugateBranch b z‖=‖z‖ := by
  cases b <;> simp [conjugateBranch]

end
end Qatlib.FrequencySectorSimilarityCandidate
