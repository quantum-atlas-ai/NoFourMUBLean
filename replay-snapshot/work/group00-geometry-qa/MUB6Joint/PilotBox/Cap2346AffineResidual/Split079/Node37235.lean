import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 37235. -/
def treeAffine37235 : Tree := .branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 2) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 0)) (.branch 3 (.leaf 2) (.leaf 0))) (.leaf 0))

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine37235 : check capTest (![⟨-2147483648, -1610612736⟩, ⟨2684354560, 3221225472⟩, ⟨-1073741824, -536870912⟩, ⟨2684354560, 3221225472⟩] : Box) treeAffine37235 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
