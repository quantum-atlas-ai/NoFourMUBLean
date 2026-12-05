import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 57126. -/
def box119 : Box := ![⟨0, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 57126. -/
def tree119 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check119 : check capTest box119 tree119 = true := by
  decide +kernel

#print axioms check119

end MUB6Joint.PilotBox.Cap2346AffineResidual
