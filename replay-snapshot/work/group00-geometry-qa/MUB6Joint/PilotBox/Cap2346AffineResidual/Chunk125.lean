import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 58575. -/
def box125 : Box := ![⟨2147483648, 4294967296⟩, ⟨-4294967296, 0⟩, ⟨0, 4294967296⟩, ⟨0, 4294967296⟩]

/-- Exact branch instructions at subdivision node 58575. -/
def tree125 : Tree :=
  .branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.leaf 0))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))))) (.leaf 1))) (.leaf 1))) (.leaf 1))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check125 : check capTest box125 tree125 = true := by
  decide +kernel

#print axioms check125

end MUB6Joint.PilotBox.Cap2346AffineResidual
