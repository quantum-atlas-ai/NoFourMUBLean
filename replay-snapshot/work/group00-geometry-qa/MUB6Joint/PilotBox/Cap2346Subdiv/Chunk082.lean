import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 86802. -/
def box082 : Box := ![⟨-2147483648, 0⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 86802. -/
def tree082 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check082 : check capTest box082 tree082 = true := by
  decide +kernel

#print axioms check082

end MUB6Joint.PilotBox.Cap2346Subdiv
