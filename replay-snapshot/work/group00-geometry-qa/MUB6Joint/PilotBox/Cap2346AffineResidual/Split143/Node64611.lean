import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 64611. -/
def treeAffine64611 : Tree := .branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.branch 0 (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 2)))))) (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.leaf 2) (.branch 2 (.branch 3 (.leaf 2) (.leaf 2)) (.branch 3 (.leaf 2) (.branch 0 (.leaf 2) (.leaf 2)))))))

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine64611 : check capTest (![⟨536870912, 1073741824⟩, ⟨2147483648, 2684354560⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩] : Box) treeAffine64611 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
