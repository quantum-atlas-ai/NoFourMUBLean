import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 1373. -/
def box003 : Box := ![⟨-3221225472, -2147483648⟩, ⟨-4294967296, -3221225472⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 1373. -/
def tree003 : Tree :=
  .branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))))) (.leaf 1)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check003 : check capTest box003 tree003 = true := by
  decide +kernel

#print axioms check003

end MUB6Joint.PilotBox.Cap2346AffineResidual
