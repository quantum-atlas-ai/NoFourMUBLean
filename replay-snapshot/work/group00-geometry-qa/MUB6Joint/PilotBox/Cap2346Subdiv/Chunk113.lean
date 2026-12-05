import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 115940. -/
def box113 : Box := ![⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩, ⟨0, 4294967296⟩]

/-- Exact branch instructions at subdivision node 115940. -/
def tree113 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check113 : check capTest box113 tree113 = true := by
  decide +kernel

#print axioms check113

end MUB6Joint.PilotBox.Cap2346Subdiv
