import MUB6Joint.PilotBox.Cap2346AffineResidual.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic

/-- Closed input box at subdivision node 53899. -/
def box112 : Box := ![⟨1073741824, 2147483648⟩, ⟨-1073741824, 0⟩, ⟨-4294967296, -3221225472⟩, ⟨0, 1073741824⟩]

/-- Exact branch instructions at subdivision node 53899. -/
def tree112 : Tree :=
  .branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))) (.leaf 0))) (.leaf 1))) (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.leaf 2))) (.leaf 0)))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))) (.leaf 0))))) (.branch 1 (.leaf 0) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))))) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))))))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 2)) (.branch 2 (.leaf 0) (.leaf 2))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))))))) (.branch 1 (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0))) (.branch 2 (.leaf 0) (.branch 3 (.leaf 1) (.leaf 0)))))) (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 1))) (.leaf 0))) (.leaf 1))))) (.branch 1 (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1)) (.branch 2 (.branch 3 (.leaf 1) (.leaf 0)) (.leaf 1))))) (.leaf 0))) (.branch 1 (.leaf 1) (.branch 2 (.branch 3 (.leaf 1) (.branch 0 (.branch 1 (.branch 2 (.leaf 0) (.leaf 1)) (.branch 2 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1)))

/-- Every finite leaf in the current subtree passed the exact integer test. -/
theorem check112 : check capTest box112 tree112 = true := by
  decide +kernel

#print axioms check112

end MUB6Joint.PilotBox.Cap2346AffineResidual
