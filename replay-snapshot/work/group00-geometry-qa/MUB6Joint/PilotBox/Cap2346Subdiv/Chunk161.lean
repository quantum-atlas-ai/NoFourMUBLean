import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 161154. -/
def box161 : Box := ![⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 161154. -/
def tree161 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check161 : check capTest box161 tree161 = true := by
  decide +kernel

#print axioms check161

end MUB6Joint.PilotBox.Cap2346Subdiv
