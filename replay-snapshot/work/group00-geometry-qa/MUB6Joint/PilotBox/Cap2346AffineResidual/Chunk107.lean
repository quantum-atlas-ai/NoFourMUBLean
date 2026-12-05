import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 50459. -/
def box107 : Box := ![⟨0, 2147483648⟩, ⟨-4294967296, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 50459. -/
def tree107 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check107 : check capTest box107 tree107 = true := by
  decide +kernel

#print axioms check107

end MUB6Joint.PilotBox.Cap2346AffineResidual
