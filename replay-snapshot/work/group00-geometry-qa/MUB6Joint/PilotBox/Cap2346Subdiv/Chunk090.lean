import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 94202. -/
def box090 : Box := ![⟨0, 1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩]

/-- Exact branch instructions at subdivision node 94202. -/
def tree090 : Tree :=
  .branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))))) (.leaf 0)) (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))))) (.leaf 1))) (.leaf 1)) (.leaf 0))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check090 : check capTest box090 tree090 = true := by
  decide +kernel

#print axioms check090

end MUB6Joint.PilotBox.Cap2346Subdiv
