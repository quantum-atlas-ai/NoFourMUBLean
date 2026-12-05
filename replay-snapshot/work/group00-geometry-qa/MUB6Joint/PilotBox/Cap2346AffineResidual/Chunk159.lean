import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 73065. -/
def box159 : Box := ![⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨2147483648, 3221225472⟩]

/-- Exact branch instructions at subdivision node 73065. -/
def tree159 : Tree :=
  .leaf 0

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check159 : check capTest box159 tree159 = true := by
  decide +kernel

#print axioms check159

end MUB6Joint.PilotBox.Cap2346AffineResidual
