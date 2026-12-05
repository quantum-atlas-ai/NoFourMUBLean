import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 76584. -/
def box166 : Box := ![⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨2147483648, 4294967296⟩, ⟨0, 4294967296⟩]

/-- Exact branch instructions at subdivision node 76584. -/
def tree166 : Tree :=
  .leaf 1

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check166 : check capTest box166 tree166 = true := by
  decide +kernel

#print axioms check166

end MUB6Joint.PilotBox.Cap2346AffineResidual
