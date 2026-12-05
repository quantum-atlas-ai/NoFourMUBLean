import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 58574. -/
def box124 : Box := ![⟨0, 2147483648⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩, ⟨0, 4294967296⟩]

/-- Exact branch instructions at subdivision node 58574. -/
def tree124 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check124 : check capTest box124 tree124 = true := by
  decide +kernel

#print axioms check124

end MUB6Joint.PilotBox.Cap2346AffineResidual
