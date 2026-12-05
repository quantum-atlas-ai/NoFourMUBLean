import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 110057. -/
def box104 : Box := ![⟨2147483648, 4294967296⟩, ⟨-2147483648, 0⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 110057. -/
def tree104 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check104 : check capTest box104 tree104 = true := by
  decide +kernel

#print axioms check104

end MUB6Joint.PilotBox.Cap2346Subdiv
