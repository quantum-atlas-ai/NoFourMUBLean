import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 127497. -/
def box127 : Box := ![⟨1073741824, 2147483648⟩, ⟨1073741824, 2147483648⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩]

/-- Exact branch instructions at subdivision node 127497. -/
def tree127 : Tree :=
  .branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 0)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 1))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1)))))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2)))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 2) (.leaf 0)) (.leaf 0))) (.leaf 1))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))))))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 1)))))))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 1)))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))))))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1)))))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0)) (.leaf 0))))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.branch 1 (.leaf 1) (.leaf 0))))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))))))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1)))))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1))))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1)))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check127 : check capTest box127 tree127 = true := by
  decide +kernel

#print axioms check127

end MUB6Joint.PilotBox.Cap2346Subdiv
