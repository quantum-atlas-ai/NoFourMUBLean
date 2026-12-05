import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 112972. -/
def box108 : Box := ![⟨0, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 112972. -/
def tree108 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check108 : check capTest box108 tree108 = true := by
  decide +kernel

#print axioms check108

end MUB6Joint.PilotBox.Cap2346Subdiv
