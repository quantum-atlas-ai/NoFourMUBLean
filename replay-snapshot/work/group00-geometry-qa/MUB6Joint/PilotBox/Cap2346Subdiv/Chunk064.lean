import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 70031. -/
def box064 : Box := ![⟨-1073741824, 0⟩, ⟨1073741824, 2147483648⟩, ⟨-3221225472, -2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 70031. -/
def tree064 : Tree :=
  .branch 3 (.leaf 0) (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.leaf 0) (.branch 2 (.leaf 2) (.leaf 0))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check064 : check capTest box064 tree064 = true := by
  decide +kernel

#print axioms check064

end MUB6Joint.PilotBox.Cap2346Subdiv
