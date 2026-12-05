import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
open NoFourMUBs.KernelAtlas

/-- Check the original physical labels beginning at source index 224. -/
theorem chunk224 : ∀ i : Fin 32,
    labEq (labT2 (224+i.val)) (labs2.getD (224+i.val) labZ) = true := by
  decide +kernel

#print axioms chunk224
end NoFourMUBs.KernelAtlas.X.SC175.CoverLabelChecks
