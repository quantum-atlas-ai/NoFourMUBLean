import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 20844. -/
def treeAffine20844 : Tree := .branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1)))) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.leaf 2))) (.leaf 0))) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 2)))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 2) (.leaf 2))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 2) (.leaf 2))))))) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.leaf 1))))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1)))) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 2))) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 2)))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2))) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)))))))

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine20844 : check capTest (![⟨-2147483648, -1879048192⟩, ⟨-536870912, 0⟩, ⟨-4294967296, -3758096384⟩, ⟨0, 536870912⟩] : Box) treeAffine20844 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
