import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 40369. -/
def box085 : Box := ![⟨-4294967296, -2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 40369. -/
def tree085 : Tree :=
  .branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1)

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check085 : check capTest box085 tree085 = true := by
  decide +kernel

#print axioms check085

end MUB6Joint.PilotBox.Cap2346AffineResidual
