import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 9639. -/
def treeAffine9639 : Tree := .branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.leaf 2))) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.leaf 2)) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1)) (.leaf 2)))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1))))

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine9639 : check capTest (![⟨-4294967296, -3221225472⟩, ⟨-2147483648, -1073741824⟩, ⟨-1073741824, 0⟩, ⟨0, 2147483648⟩] : Box) treeAffine9639 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
