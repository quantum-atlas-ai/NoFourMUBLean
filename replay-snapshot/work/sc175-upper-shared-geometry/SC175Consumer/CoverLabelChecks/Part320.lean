import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
open NoFourMUBs.KernelAtlas

/-- Check the original physical labels beginning at source index 320. -/
theorem chunk320 : ∀ i : Fin 32,
    labEq (labT2 (320+i.val)) (labs2.getD (320+i.val) labZ) = true := by
  decide +kernel

#print axioms chunk320
end NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
