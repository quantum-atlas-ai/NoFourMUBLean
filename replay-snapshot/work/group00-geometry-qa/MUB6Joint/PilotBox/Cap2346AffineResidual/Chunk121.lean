import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 57176. -/
def box121 : Box := ![⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 57176. -/
def tree121 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check121 : check capTest box121 tree121 = true := by
  decide +kernel

#print axioms check121

end MUB6Joint.PilotBox.Cap2346AffineResidual
