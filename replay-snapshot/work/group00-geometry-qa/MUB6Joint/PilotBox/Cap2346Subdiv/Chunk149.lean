import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 151807. -/
def box149 : Box := ![⟨2147483648, 4294967296⟩, ⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 151807. -/
def tree149 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check149 : check capTest box149 tree149 = true := by
  decide +kernel

#print axioms check149

end MUB6Joint.PilotBox.Cap2346Subdiv
