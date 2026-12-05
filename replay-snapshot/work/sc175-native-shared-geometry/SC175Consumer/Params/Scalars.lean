import KernelAtlas.X.SC175.T2Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Scalar inequalities for the original SC175 tangent parameters. -/
theorem scalar_bounds :
    pq.E * (12 + pq.E) * cfg.Z ^ 2 ≤ (t2cfg.ke : ℚ) ∧
    pq.E * cfg.Z ≤ (t2cfg.eZ : ℚ) ∧ 0 < tq2.DT ∧ 0 ≤ tq2.rHbar ∧ 0 ≤ tq2.nbar := by
  change (((36963 : ℚ) / 549755813888) * (12+((36963 : ℚ) / 549755813888)) * (268435456:ℚ)^2 ≤ 58137772358) ∧
    (((36963 : ℚ) / 549755813888) * 268435456 ≤ 19) ∧ (0 < (6:ℚ)) ∧ (0 ≤ ((15312037181 : ℚ) / 549755813888)) ∧ (0 ≤ ((273535481 : ℚ) / 68719476736))
  decide +kernel

/-- The published norm parameter is nonnegative. -/
theorem nonnegative_bar : 0 ≤ pq.Kbar := by
  change 0 ≤ ((1000000001 : ℚ) / 1000000000)
  decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.CoverParams
