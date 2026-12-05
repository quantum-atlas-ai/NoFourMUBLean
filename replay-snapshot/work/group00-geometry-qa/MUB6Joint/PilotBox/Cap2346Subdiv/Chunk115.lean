import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 115988. -/
def box115 : Box := ![⟨0, 4294967296⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 115988. -/
def tree115 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check115 : check capTest box115 tree115 = true := by
  decide +kernel

#print axioms check115

end MUB6Joint.PilotBox.Cap2346Subdiv
