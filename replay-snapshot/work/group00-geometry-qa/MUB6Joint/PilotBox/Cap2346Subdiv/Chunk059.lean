import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 66887. -/
def box059 : Box := ![⟨-1073741824, 0⟩, ⟨0, 1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨1073741824, 2147483648⟩]

/-- Exact branch instructions at subdivision node 66887. -/
def tree059 : Tree :=
  .branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.branch 2 (.branch 3 (.leaf 2) (.leaf 2)) (.leaf 2)))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check059 : check capTest box059 tree059 = true := by
  decide +kernel

#print axioms check059

end MUB6Joint.PilotBox.Cap2346Subdiv
