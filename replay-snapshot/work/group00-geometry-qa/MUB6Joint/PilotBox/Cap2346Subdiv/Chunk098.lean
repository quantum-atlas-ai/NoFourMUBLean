import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 104046. -/
def box098 : Box := ![⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 104046. -/
def tree098 : Tree :=
  .branch 0 (.leaf 0) (.leaf 1)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check098 : check capTest box098 tree098 = true := by
  decide +kernel

#print axioms check098

end MUB6Joint.PilotBox.Cap2346Subdiv
