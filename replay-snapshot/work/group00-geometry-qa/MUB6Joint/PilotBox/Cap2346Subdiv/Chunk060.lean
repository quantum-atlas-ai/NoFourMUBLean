import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 66900. -/
def box060 : Box := ![⟨-1073741824, 0⟩, ⟨0, 1073741824⟩, ⟨-3221225472, -2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 66900. -/
def tree060 : Tree :=
  .leaf 0

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check060 : check capTest box060 tree060 = true := by
  decide +kernel

#print axioms check060

end MUB6Joint.PilotBox.Cap2346Subdiv
