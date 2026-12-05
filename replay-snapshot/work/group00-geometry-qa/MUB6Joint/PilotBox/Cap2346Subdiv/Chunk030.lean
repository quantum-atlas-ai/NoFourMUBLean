import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 35599. -/
def box030 : Box := ![⟨-4294967296, 0⟩, ⟨-4294967296, 0⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 35599. -/
def tree030 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check030 : check capTest box030 tree030 = true := by
  decide +kernel

#print axioms check030

end MUB6Joint.PilotBox.Cap2346Subdiv
