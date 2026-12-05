import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 41997. -/
def treeAffine41997 : Tree := .branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.branch 0 (.leaf 0) (.branch 1 (.leaf 2) (.leaf 0))))) (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 0)))) (.branch 1 (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 2))) (.branch 2 (.leaf 2) (.branch 3 (.leaf 2) (.leaf 2))))) (.leaf 0)

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine41997 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨0, 536870912⟩, ⟨3221225472, 4294967296⟩] : Box) treeAffine41997 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
