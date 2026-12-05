import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 16439. -/
def box033 : Box := ![⟨-1073741824, 0⟩, ⟨-4294967296, -2147483648⟩, ⟨-2147483648, 0⟩, ⟨0, 2147483648⟩]

/-- Exact branch instructions at subdivision node 16439. -/
def tree033 : Tree :=
  .branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.leaf 2))))) (.branch 2 (.leaf 2) (.leaf 2))))) (.leaf 1))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.leaf 2)) (.leaf 1)))) (.branch 2 (.leaf 2) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 0) (.branch 1 (.leaf 0) (.leaf 2)))) (.leaf 1)) (.leaf 2)))) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 2)) (.branch 3 (.leaf 0) (.leaf 2))) (.leaf 0)) (.branch 1 (.branch 2 (.branch 3 (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)))) (.leaf 0))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 1))) (.leaf 1)) (.leaf 2)) (.leaf 1))) (.leaf 1))) (.leaf 1))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 0) (.branch 0 (.branch 1 (.branch 2 (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.leaf 0))))) (.leaf 1)) (.leaf 0)) (.branch 1 (.leaf 1) (.leaf 0)))) (.leaf 0))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check033 : check capTest box033 tree033 = true := by
  decide +kernel

#print axioms check033

end MUB6Joint.PilotBox.Cap2346AffineResidual
