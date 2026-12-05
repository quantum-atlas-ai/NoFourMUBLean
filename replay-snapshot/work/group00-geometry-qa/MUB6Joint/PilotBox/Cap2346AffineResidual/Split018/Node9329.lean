import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 9329. -/
def treeAffine9329 : Tree := .branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 2)))) (.leaf 0)))

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine9329 : check capTest (![⟨-4294967296, -3758096384⟩, ⟨-2147483648, -1073741824⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩] : Box) treeAffine9329 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
