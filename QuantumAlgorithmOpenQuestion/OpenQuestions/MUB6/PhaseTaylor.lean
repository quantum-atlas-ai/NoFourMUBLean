import QuantumAlgorithmDev.Papers.QuantumLinearDifferentialEquations2017.Theorem5V2Aux2
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

open QuantumAlgorithm.Papers.QuantumLinearDifferentialEquations2017

/-- The sharp global phase remainder is a specialization of the existing
stable half-plane integral Taylor remainder. There is no small-angle premise. -/
theorem phase_taylor_remainder (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  have hre : (Complex.I * (t : ℂ)).re ≤ 0 := by simp
  have hpoly : taylorPoly 1 (Complex.I * (t : ℂ)) =
      1 + Complex.I * (t : ℂ) := by
    norm_num [taylorPoly, Finset.sum_range_succ]
  have hbound := taylorPoly_defect_halfPlane 1 (Complex.I * (t : ℂ)) hre
  simpa [hpoly, sub_add_eq_sub_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Nat.factorial] using hbound

end QuantumAlgorithm.OpenQuestions.MUB6
