import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
open NoFourMUBs.KernelAtlas

/-- Check the original physical labels beginning at source index 288. -/
theorem chunk288 : ∀ i : Fin 32,
    labEq (labT2 (288+i.val)) (labs2.getD (288+i.val) labZ) = true := by
  decide +kernel

#print axioms chunk288
end NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
