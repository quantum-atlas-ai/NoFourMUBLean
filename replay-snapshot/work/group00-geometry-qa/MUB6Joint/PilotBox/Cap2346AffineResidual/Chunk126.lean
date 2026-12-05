import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 58622. -/
def box126 : Box := ![⟨0, 4294967296⟩, ⟨0, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨-4294967296, 0⟩]

/-- Exact branch instructions at subdivision node 58622. -/
def tree126 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check126 : check capTest box126 tree126 = true := by
  decide +kernel

#print axioms check126

end MUB6Joint.PilotBox.Cap2346AffineResidual
