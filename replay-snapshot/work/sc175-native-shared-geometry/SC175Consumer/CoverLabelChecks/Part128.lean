import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
open NoFourMUBs.KernelAtlas

/-- Check the original physical labels beginning at source index 128. -/
theorem chunk128 : ∀ i : Fin 32,
    labEq (labT2 (128+i.val)) (labs2.getD (128+i.val) labZ) = true := by
  decide +kernel

#print axioms chunk128
end NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
