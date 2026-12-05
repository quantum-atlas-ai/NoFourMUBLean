import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 55479. -/
def box050 : Box := ![⟨-4294967296, -3221225472⟩, ⟨2147483648, 4294967296⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 55479. -/
def tree050 : Tree :=
  .branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0))))) (.leaf 0)))) (.leaf 1)) (.leaf 0))) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0))) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0))) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0))))) (.leaf 0))))) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.leaf 0)) (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.leaf 0)) (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))) (.leaf 0))))) (.leaf 0))))) (.leaf 0)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check050 : check capTest box050 tree050 = true := by
  decide +kernel

#print axioms check050

end MUB6Joint.PilotBox.Cap2346Subdiv
