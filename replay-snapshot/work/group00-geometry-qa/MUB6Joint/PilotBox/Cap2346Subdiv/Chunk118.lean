import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 119698. -/
def box118 : Box := ![⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨1073741824, 2147483648⟩]

/-- Exact branch instructions at subdivision node 119698. -/
def tree118 : Tree :=
  .branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2))) (.leaf 2)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2))) (.leaf 2)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 0)) (.branch 3 (.leaf 2) (.leaf 2))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2))))) (.branch 0 (.leaf 2) (.leaf 2))) (.branch 3 (.leaf 0) (.leaf 2))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2))) (.leaf 0)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2))) (.leaf 2))) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 2)))) (.leaf 2))))) (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2)))) (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 0)))) (.leaf 2))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check118 : check capTest box118 tree118 = true := by
  decide +kernel

#print axioms check118

end MUB6Joint.PilotBox.Cap2346Subdiv
