import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 73060. -/
def box158 : Box := ![⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 73060. -/
def tree158 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check158 : check capTest box158 tree158 = true := by
  decide +kernel

#print axioms check158

end MUB6Joint.PilotBox.Cap2346AffineResidual
