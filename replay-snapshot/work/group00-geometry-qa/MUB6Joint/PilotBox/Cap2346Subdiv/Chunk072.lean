import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 78776. -/
def box072 : Box := ![⟨-4294967296, 0⟩, ⟨0, 4294967296⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 78776. -/
def tree072 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check072 : check capTest box072 tree072 = true := by
  decide +kernel

#print axioms check072

end MUB6Joint.PilotBox.Cap2346Subdiv
