import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 159911. -/
def box155 : Box := ![⟨2684354560, 3221225472⟩, ⟨1073741824, 2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨2147483648, 3221225472⟩]

/-- Exact branch instructions at subdivision node 159911. -/
def tree155 : Tree :=
  .branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 0))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))) (.leaf 1))) (.leaf 1)) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0))))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 0)) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0)) (.leaf 0))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check155 : check capTest box155 tree155 = true := by
  decide +kernel

#print axioms check155

end MUB6Joint.PilotBox.Cap2346Subdiv
