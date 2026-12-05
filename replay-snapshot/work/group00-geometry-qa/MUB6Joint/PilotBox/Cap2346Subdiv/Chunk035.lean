import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 38723. -/
def box035 : Box := ![⟨-4294967296, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩, ⟨0, 4294967296⟩]

/-- Exact branch instructions at subdivision node 38723. -/
def tree035 : Tree :=
  .branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 0)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 0))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check035 : check capTest box035 tree035 = true := by
  decide +kernel

#print axioms check035

end MUB6Joint.PilotBox.Cap2346Subdiv
