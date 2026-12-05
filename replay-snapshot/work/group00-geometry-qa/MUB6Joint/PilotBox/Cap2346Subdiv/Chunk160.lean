import MUB6Joint.PilotBox.Cap2346Subdiv.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 161149. -/
def box160 : Box := ![⟨0, 4294967296⟩, ⟨0, 4294967296⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 161149. -/
def tree160 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check160 : check capTest box160 tree160 = true := by
  decide +kernel

#print axioms check160

end MUB6Joint.PilotBox.Cap2346Subdiv
