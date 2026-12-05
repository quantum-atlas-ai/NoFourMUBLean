import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 119843. -/
def box119 : Box := ![⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨-3221225472, -2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 119843. -/
def tree119 : Tree :=
  .leaf 0

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check119 : check capTest box119 tree119 = true := by
  decide +kernel

#print axioms check119

end MUB6Joint.PilotBox.Cap2346Subdiv
