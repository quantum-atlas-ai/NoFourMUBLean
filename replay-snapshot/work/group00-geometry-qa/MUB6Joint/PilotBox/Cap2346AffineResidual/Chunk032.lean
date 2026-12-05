import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 16438. -/
def box032 : Box := ![⟨-2147483648, -1073741824⟩, ⟨-3221225472, -2147483648⟩, ⟨-1073741824, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 16438. -/
def tree032 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check032 : check capTest box032 tree032 = true := by
  decide +kernel

#print axioms check032

end MUB6Joint.PilotBox.Cap2346AffineResidual
