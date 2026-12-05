import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 15514. -/
def box030 : Box := ![⟨-2147483648, -1610612736⟩, ⟨-2684354560, -2147483648⟩, ⟨-2147483648, -1073741824⟩, ⟨1073741824, 2147483648⟩]

/-- Exact branch instructions at subdivision node 15514. -/
def tree030 : Tree :=
  .branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.leaf 2)))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 1))) (.leaf 1)) (.branch 2 (.leaf 2) (.leaf 1)))) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 0))) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.leaf 0)) (.branch 3 (.leaf 2) (.leaf 2))) (.leaf 2)))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.branch 3 (.leaf 1) (.leaf 2))) (.leaf 2)) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 2)) (.leaf 2))))) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)) (.branch 3 (.leaf 0) (.leaf 2)))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.leaf 2)) (.branch 1 (.leaf 2) (.leaf 2)))) (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 1)) (.leaf 2)) (.leaf 2)))) (.branch 2 (.leaf 2) (.leaf 0)))) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 2))) (.branch 1 (.leaf 0) (.leaf 2))) (.leaf 0)) (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.leaf 2))) (.branch 0 (.branch 1 (.leaf 0) (.leaf 2)) (.leaf 2)))) (.branch 2 (.branch 3 (.leaf 2) (.leaf 2)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.branch 0 (.leaf 2) (.leaf 2))) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2))) (.branch 2 (.leaf 2) (.leaf 2))))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.branch 0 (.leaf 2) (.leaf 2))) (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2))) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 0)) (.leaf 0)) (.branch 0 (.leaf 2) (.leaf 2))) (.branch 3 (.leaf 0) (.leaf 2)))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 2) (.leaf 2)) (.branch 3 (.leaf 2) (.leaf 2))) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.leaf 2)))) (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.branch 2 (.branch 3 (.leaf 0) (.leaf 2)) (.leaf 0))))) (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.leaf 1)) (.leaf 0)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 0)) (.leaf 0)))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check030 : check capTest box030 tree030 = true := by
  decide +kernel

#print axioms check030

end MUB6Joint.PilotBox.Cap2346AffineResidual
