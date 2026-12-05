import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 78781. -/
def box073 : Box := ![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 78781. -/
def tree073 : Tree :=
  .branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check073 : check capTest box073 tree073 = true := by
  decide +kernel

#print axioms check073

end MUB6Joint.PilotBox.Cap2346Subdiv
