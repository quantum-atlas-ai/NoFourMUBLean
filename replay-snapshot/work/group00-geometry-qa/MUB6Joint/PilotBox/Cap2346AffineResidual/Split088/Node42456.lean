import MUB6Joint.PilotBox.Cap2346AffineResidual.Data


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- This is the exact original subtree at byte offset 42456. -/
def treeAffine42456 : Tree := .leaf 0

/-- Check the original box and all leaf tests in this subtree. -/
theorem checkAffine42456 : check capTest (![⟨-2684354560, -2147483648⟩, ⟨536870912, 1073741824⟩, ⟨536870912, 1073741824⟩, ⟨3758096384, 4294967296⟩] : Box) treeAffine42456 = true := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346AffineResidual
