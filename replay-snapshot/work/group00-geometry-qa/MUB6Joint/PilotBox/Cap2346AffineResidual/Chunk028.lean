import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 14470. -/
def box028 : Box := ![⟨-2147483648, -1073741824⟩, ⟨-3221225472, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨0, 1073741824⟩]

/-- Exact branch instructions at subdivision node 14470. -/
def tree028 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check028 : check capTest box028 tree028 = true := by
  decide +kernel

#print axioms check028

end MUB6Joint.PilotBox.Cap2346AffineResidual
