import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 59946. -/
def box129 : Box := ![⟨0, 1073741824⟩, ⟨0, 1073741824⟩, ⟨-4294967296, -3221225472⟩, ⟨1073741824, 2147483648⟩]

/-- Exact branch instructions at subdivision node 59946. -/
def tree129 : Tree :=
  .branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.branch 2 (.leaf 2) (.leaf 2)))) (.leaf 2)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf 2) (.leaf 2)) (.branch 1 (.branch 2 (.leaf 2) (.leaf 2)) (.branch 2 (.leaf 2) (.leaf 2)))) (.leaf 2)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 0)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.leaf 0)) (.leaf 2)))) (.branch 0 (.leaf 2) (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))))) (.branch 3 (.leaf 0) (.leaf 2))) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 2)) (.leaf 0)) (.leaf 2)) (.branch 2 (.branch 3 (.branch 0 (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 2))) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2)))) (.branch 0 (.leaf 2) (.branch 1 (.leaf 2) (.leaf 2)))) (.branch 3 (.leaf 2) (.leaf 2))))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check129 : check capTest box129 tree129 = true := by
  decide +kernel

#print axioms check129

end MUB6Joint.PilotBox.Cap2346AffineResidual
