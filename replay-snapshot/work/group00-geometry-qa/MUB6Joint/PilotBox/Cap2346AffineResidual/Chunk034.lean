import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 16648. -/
def box034 : Box := ![⟨-2147483648, -1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨-2147483648, 0⟩, ⟨2147483648, 4294967296⟩]

/-- Exact branch instructions at subdivision node 16648. -/
def tree034 : Tree :=
  .branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))))) (.leaf 0))))) (.leaf 0)) (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)))) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0)))) (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))) (.leaf 1)) (.leaf 0)) (.branch 3 (.leaf 1) (.leaf 0))))) (.leaf 0))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check034 : check capTest box034 tree034 = true := by
  decide +kernel

#print axioms check034

end MUB6Joint.PilotBox.Cap2346AffineResidual
