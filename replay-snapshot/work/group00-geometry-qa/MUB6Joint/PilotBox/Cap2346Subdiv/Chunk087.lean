import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 92251. -/
def box087 : Box := ![⟨0, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨-4294967296, 0⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 92251. -/
def tree087 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check087 : check capTest box087 tree087 = true := by
  decide +kernel

#print axioms check087

end MUB6Joint.PilotBox.Cap2346Subdiv
